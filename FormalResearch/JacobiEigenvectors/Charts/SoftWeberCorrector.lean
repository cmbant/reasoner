module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SoftWeberCoordC4
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrector

/-!
# Paper J, Phase III soft half: Weber corrector, `V₀ > 0`, and lattice defects on `[0, u_c - η/2]`

Source: `charts.tex` `lem:cha-L`, `prop:cha-halfrow`, `thm:cha-PC`; `engine.tex` `thm:eng-corr`.

Discharges the Weber half of the soft-edge chart at `m = 1` from `PrincipalReg F K 4`, `HypOn F K`,
and `LatticeRem2 F K` (implied by `EK F K Kidx r`):

1. **Two-sided Hestenes rescaling & jet family** (`hestenes4Both_rescale`, `jetFam_hestenes4Both_unit`):
   `hestenes4Both T (fun v => g (v / T)) u = hestenes4Both 1 g (u / T)`, turning the rescaled
   `C^4` jet family of `softWeberY` on `Icc 0 1` into a `C^4` jet family of `softWeberYExt` on
   any fixed interval `[-(2 ε_w), c_0 + 2 ε_w]` over a small neighborhood of `μ_0 ∈ K`.
2. **Strict positivity of `softV0` & `X`-continuity of `softG0W`** (`softV0_pos_on`,
   `softG0W_continuousOn_X`): on `[0, u_c - η/2]`, `V0_sq_mul_of_langer` with `softWeberLanger_eq`
   gives `V₀² (Y² - 4u) = -T(u; X) ≥ c_T > 0`; at `u = 0`,
   `weberV0sym (Y 0) (Y' 0) 0 = exp(-(Y(0)/2) Y'(0)) > 0`, so by IVT `V₀ ≥ vlo > 0`.
3. **Uniform Weber model bounds** (`softWeber_model_uniform`): finite open cover of compact `K`
   + `bsb_of_jetFam` + `model_family_facts` + `weber_K0_engine` + `uniform_of_paf_pointwise`.
4. **Lattice comparison** (`softWeber_lattice_defect`): combines `softWeber_model_uniform` with
   `LatticeRem2 F K` (`weberPP_close`, `weberQQ_close`) to discharge `cas_lbW`, `defect0W`,
   `defect1W`, `A_bdW`, `B_bdW` for both `chainW` and patch 1 of `softChain`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA
open FormalResearch.JacobiEigenvectors.Engine

private lemma jetFam_mono_param {Q : Type*} [TopologicalSpace Q] {S S' : Set Q} {J : Set ℝ} {N : ℕ}
    {g : Q → ℝ → ℝ} (h : JetFam S J N g) (hsub : S' ⊆ S) : JetFam S' J N g :=
  ⟨fun p hp => h.1 p (hsub hp), fun j hj => (h.2 j hj).mono (Set.prod_mono_left hsub)⟩

private lemma iteratedDerivWithin_congr_nhds {f g : ℝ → ℝ} {s t : Set ℝ} {x : ℝ}
    (hset : s =ᶠ[𝓝 x] t) (hfn : f =ᶠ[𝓝 x] g) :
    ∀ k : ℕ, iteratedDerivWithin k f s x = iteratedDerivWithin k g t x := by
  intro k
  induction k generalizing x with
  | zero => simp [iteratedDerivWithin_zero, hfn.eq_of_nhds]
  | succ k ih =>
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, derivWithin_congr_set hset]
    have hev : iteratedDerivWithin k f s =ᶠ[𝓝 x] iteratedDerivWithin k g t := by
      filter_upwards [hset.eventually_nhds, hfn.eventually_nhds] with y hsy hfy
      exact ih hsy hfy
    exact (hev.filter_mono nhdsWithin_le_nhds).derivWithin_eq (ih hset hfn)

private lemma isCompact_sep_le {α : Type*} [TopologicalSpace α] {C : Set α} (hC : IsCompact C)
    {f : α → ℝ} (hf : ContinuousOn f C) (c : ℝ) : IsCompact {x ∈ C | f x ≤ c} := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hcl : IsClosed {x : C | f x.1 ≤ c} :=
    isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp hf)
  have himg : (Subtype.val : C → α) '' {x : C | f x.1 ≤ c} = {x ∈ C | f x ≤ c} := by
    ext x; constructor
    · rintro ⟨⟨y, hy⟩, hfy, rfl⟩; exact ⟨hy, hfy⟩
    · rintro ⟨hx, hfx⟩; exact ⟨⟨x, hx⟩, hfx, rfl⟩
  rw [← himg]
  exact (isCompact_univ.of_isClosed_subset hcl (subset_univ _)).image continuous_subtype_val

/-! ### Section 1: Two-sided Hestenes rescaling and jet family -/

/-- `hestenes4` commutes with positive linear rescaling. -/
lemma hestenes4_rescale {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ) (u : ℝ) :
    hestenes4 (fun v => g (v / T)) u = hestenes4 g (u / T) := by
  unfold hestenes4
  have hiff : (0 ≤ u) ↔ (0 ≤ u / T) := ⟨fun h => div_nonneg h hT.le, fun h => by
    have := mul_nonneg h hT.le; rwa [div_mul_cancel₀ _ hT.ne'] at this⟩
  by_cases hu : 0 ≤ u
  · simp only [hu, hiff.mp hu, ↓reduceIte]
  · have hu' : ¬(0 ≤ u / T) := fun h => hu (hiff.mpr h)
    simp only [hu, hu', ↓reduceIte]
    have hmul : ∀ c : ℝ, c * u / T = c * (u / T) := fun c => by ring
    have hneg : (-u) / T = -(u / T) := by ring
    simp only [hmul, hneg]

/-- `hestenes4Both` commutes with positive linear rescaling. -/
lemma hestenes4Both_rescale {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ) (u : ℝ) :
    hestenes4Both T (fun v => g (v / T)) u = hestenes4Both 1 g (u / T) := by
  unfold hestenes4Both
  have hiff : (u < 0) ↔ (u / T < 0) := ⟨fun h => div_neg_of_neg_of_pos h hT, fun h => by
    have := mul_neg_of_neg_of_pos h hT; rwa [div_mul_cancel₀ _ hT.ne'] at this⟩
  by_cases hu : u < 0
  · simp only [hu, hiff.mp hu, ↓reduceIte]
    exact hestenes4_rescale hT g u
  · have hu' : ¬(u / T < 0) := fun h => hu (hiff.mpr h)
    simp only [hu, hu', ↓reduceIte]
    have heq : (fun t => g ((T - t) / T)) = (fun t => (fun s => g (1 - s)) (t / T)) := by
      ext t; congr 1; field_simp [hT.ne']
    rw [heq, hestenes4_rescale hT (fun s => g (1 - s)) (T - u)]
    congr 1; field_simp [hT.ne']

/-- If `g : Q → ℝ → ℝ` is `JetFam S (Icc 0 1) 4`, then `hestenes4Both 1 (g p)` is
`JetFam S (Icc (-(1/16)) (1 + 1/16)) 4`. -/
lemma jetFam_hestenes4Both_unit {Q : Type*} [TopologicalSpace Q] {S : Set Q} {g : Q → ℝ → ℝ}
    (hg : JetFam S (Icc 0 1) 4 g) :
    JetFam S (Icc (-(1 / 16 : ℝ)) (1 + 1 / 16)) 4 (fun p s => hestenes4Both 1 (g p) s) := by
  let E : Set ℝ := Icc (-(1 / 16 : ℝ)) (1 + 1 / 16)
  let EL : Set ℝ := Icc (-(1 / 16 : ℝ)) 1
  let ER : Set ℝ := Icc 0 (1 + 1 / 16)
  have hEL : UniqueDiffOn ℝ EL := uniqueDiffOn_Icc (by norm_num)
  have hER : UniqueDiffOn ℝ ER := uniqueDiffOn_Icc (by norm_num)
  -- Left half `hestenes4 (g p)` on `EL`
  have hL : JetFam S EL 4 (fun p s => hestenes4 (g p) s) := jetFam_hestenes4 one_pos hg
  -- Reversed `gR p t = g p (1 - t)` on `Icc 0 1`
  have hgR : JetFam S (Icc 0 1) 4 (fun p t => g p (1 - t)) := by
    refine ⟨fun p hp => (hg.1 p hp).comp (contDiffOn_const.sub contDiffOn_id)
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩), fun j hj => ?_⟩
    have hcont : ContinuousOn (fun w : Q × ℝ =>
        (-1 : ℝ) ^ j * iteratedDerivWithin j (g w.1) (Icc 0 1) (1 - w.2)) (S ×ˢ Icc 0 1) :=
      continuousOn_const.mul ((hg.2 j hj).comp
        (continuous_fst.continuousOn.prodMk (continuousOn_const.sub continuous_snd.continuousOn))
        (fun w (hw : w ∈ S ×ˢ Icc 0 1) => ⟨hw.1,
          show 0 ≤ 1 - w.2 by linarith [hw.2.2], show 1 - w.2 ≤ 1 by linarith [hw.2.1]⟩))
    exact hcont.congr fun w hw =>
      iteratedDerivWithin_sub_left one_pos (hg.1 w.1 hw.1) j hj w.2 hw.2
  have hR0 : JetFam S EL 4 (fun p s => hestenes4 (fun t => g p (1 - t)) s) :=
    jetFam_hestenes4 one_pos hgR
  -- Right half `hestenes4 (gR p) (1 - s)` on `ER`
  have hR : JetFam S ER 4 (fun p s => hestenes4 (fun t => g p (1 - t)) (1 - s)) := by
    have hsub_maps : Set.MapsTo (fun s : ℝ => 1 - s) ER EL :=
      fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨fun p hp => (hR0.1 p hp).comp (contDiffOn_const.sub contDiffOn_id) hsub_maps, fun j hj => ?_⟩
    have hiter : ∀ (f : ℝ → ℝ), ContDiffOn ℝ 4 f EL → ∀ k ≤ 4, ∀ s ∈ ER,
        iteratedDerivWithin k (fun v => f (1 - v)) ER s =
          (-1 : ℝ) ^ k * iteratedDerivWithin k f EL (1 - s) := by
      intro f hf k hk
      induction k with
      | zero => intro s _; simp [iteratedDerivWithin_zero]
      | succ k ih =>
        intro s hs
        have hfk : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f EL := hf.of_le (by exact_mod_cast hk)
        have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k f EL) EL :=
          hfk.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self k) hEL
        have h1 : HasDerivWithinAt (fun v : ℝ => 1 - v) (-1) ER s := by
          have h0 : HasDerivWithinAt (fun v : ℝ => 1 - v) (0 - 1) ER s :=
            (hasDerivWithinAt_const s ER 1).sub (hasDerivWithinAt_id s ER)
          rwa [zero_sub] at h0
        have h2 := ((hdiff (1 - s) (hsub_maps hs)).hasDerivWithinAt.comp s h1 hsub_maps).const_mul ((-1 : ℝ) ^ k)
        have h3 := h2.congr (fun v hv => ih (by omega) v hv) (ih (by omega) s hs)
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, h3.derivWithin (hER s hs)]
        ring
    have hcont : ContinuousOn (fun w : Q × ℝ =>
        (-1 : ℝ) ^ j * iteratedDerivWithin j (fun t => hestenes4 (fun u => g w.1 (1 - u)) t) EL (1 - w.2)) (S ×ˢ ER) :=
      continuousOn_const.mul ((hR0.2 j hj).comp
        (continuous_fst.continuousOn.prodMk (continuousOn_const.sub continuous_snd.continuousOn))
        (fun w (hw : w ∈ S ×ˢ ER) => ⟨hw.1, hsub_maps hw.2⟩))
    exact hcont.congr fun w hw => hiter _ (hR0.1 w.1 hw.1) j hj w.2 hw.2
  -- Glue `hL` and `hR` on `E = EL ∪ ER`
  have hcd : ∀ p ∈ S, ContDiffOn ℝ 4 (fun s => hestenes4Both 1 (g p) s) E := by
    intro p hp s hs
    rcases lt_or_ge s (3 / 4 : ℝ) with hlt | hge
    · have hmem : EL ∈ 𝓝[E] s :=
        mem_nhdsWithin.mpr ⟨Iio (3 / 4 : ℝ), isOpen_Iio, hlt,
          fun v hv => ⟨hv.2.1, by have : v < 3 / 4 := hv.1; linarith⟩⟩
      exact ((hL.1 p hp s ⟨hs.1, by linarith⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun v hv => hestenes4Both_eq_left (by linarith [hv.2]))
        (hestenes4Both_eq_left (by linarith))
    · have hmem : ER ∈ 𝓝[E] s :=
        mem_nhdsWithin.mpr ⟨Ioi (1 / 4 : ℝ), isOpen_Ioi, show (1 / 4 : ℝ) < s by linarith,
          fun v hv => ⟨by have : (1 / 4 : ℝ) < v := hv.1; linarith, hv.2.2⟩⟩
      exact ((hR.1 p hp s ⟨by linarith, hs.2⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun v hv => hestenes4Both_eq_right (by linarith [hv.1]))
        (hestenes4Both_eq_right (by linarith))
  refine ⟨hcd, fun j hj w hw => ?_⟩
  rcases lt_or_ge w.2 (3 / 4 : ℝ) with hlt | hge
  · have hmem : S ×ˢ EL ∈ 𝓝[S ×ˢ E] w :=
      mem_nhdsWithin.mpr ⟨Prod.snd ⁻¹' Iio (3 / 4 : ℝ), isOpen_Iio.preimage continuous_snd, hlt,
        fun v hv => ⟨hv.2.1, hv.2.2.1, by have : v.2 < 3 / 4 := hv.1; linarith⟩⟩
    have hcont_L : ContinuousWithinAt (fun v : Q × ℝ =>
        iteratedDerivWithin j (fun s => hestenes4 (g v.1) s) EL v.2) (S ×ˢ E) w :=
      (hL.2 j hj w ⟨hw.1, hw.2.1, by linarith⟩).mono_of_mem_nhdsWithin hmem
    have heq_ev : (fun v : Q × ℝ => iteratedDerivWithin j (fun s => hestenes4Both 1 (g v.1) s) E v.2)
        =ᶠ[𝓝[S ×ˢ E] w] (fun v : Q × ℝ => iteratedDerivWithin j (fun s => hestenes4 (g v.1) s) EL v.2) := by
      refine Filter.eventually_of_mem (mem_nhdsWithin.mpr
        ⟨Prod.snd ⁻¹' Iio (3 / 4 : ℝ), isOpen_Iio.preimage continuous_snd, hlt,
          show Prod.snd ⁻¹' Iio (3 / 4 : ℝ) ∩ S ×ˢ E ⊆ {v : Q × ℝ | v.2 < 3 / 4} from fun v hv => hv.1⟩) ?_
      intro v (hv2 : v.2 < 3 / 4)
      have hset : E =ᶠ[𝓝 v.2] EL :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hv2) fun x (hx : x < 3 / 4) =>
          ⟨fun (h : x ∈ E) => show x ∈ EL from ⟨h.1, by linarith⟩,
            fun (h : x ∈ EL) => show x ∈ E from ⟨h.1, by linarith⟩⟩
      have hfn : (fun s => hestenes4Both 1 (g v.1) s) =ᶠ[𝓝 v.2] (fun s => hestenes4 (g v.1) s) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hv2) fun x (hx : x < 3 / 4) =>
          hestenes4Both_eq_left (by linarith)
      exact iteratedDerivWithin_congr_nhds hset hfn j
    exact hcont_L.congr_of_eventuallyEq heq_ev (heq_ev.self_of_nhdsWithin hw)
  · have hgt : (1 / 4 : ℝ) < w.2 := by linarith
    have hmem : S ×ˢ ER ∈ 𝓝[S ×ˢ E] w :=
      mem_nhdsWithin.mpr ⟨Prod.snd ⁻¹' Ioi (1 / 4 : ℝ), isOpen_Ioi.preimage continuous_snd, hgt,
        fun v hv => ⟨hv.2.1, by have : (1 / 4 : ℝ) < v.2 := hv.1; linarith, hv.2.2.2⟩⟩
    have hcont_R : ContinuousWithinAt (fun v : Q × ℝ =>
        iteratedDerivWithin j (fun s => hestenes4 (fun t => g v.1 (1 - t)) (1 - s)) ER v.2) (S ×ˢ E) w :=
      (hR.2 j hj w ⟨hw.1, by linarith, hw.2.2⟩).mono_of_mem_nhdsWithin hmem
    have heq_ev : (fun v : Q × ℝ => iteratedDerivWithin j (fun s => hestenes4Both 1 (g v.1) s) E v.2)
        =ᶠ[𝓝[S ×ˢ E] w] (fun v : Q × ℝ =>
          iteratedDerivWithin j (fun s => hestenes4 (fun t => g v.1 (1 - t)) (1 - s)) ER v.2) := by
      refine Filter.eventually_of_mem (mem_nhdsWithin.mpr
        ⟨Prod.snd ⁻¹' Ioi (1 / 4 : ℝ), isOpen_Ioi.preimage continuous_snd, hgt,
          show Prod.snd ⁻¹' Ioi (1 / 4 : ℝ) ∩ S ×ˢ E ⊆ {v : Q × ℝ | (1 / 4 : ℝ) < v.2} from fun v hv => hv.1⟩) ?_
      intro v (hv2 : (1 / 4 : ℝ) < v.2)
      have hset : E =ᶠ[𝓝 v.2] ER :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hv2) fun x (hx : (1 / 4 : ℝ) < x) =>
          ⟨fun (h : x ∈ E) => show x ∈ ER from ⟨by linarith, h.2⟩,
            fun (h : x ∈ ER) => show x ∈ E from ⟨by linarith, h.2⟩⟩
      have hfn : (fun s => hestenes4Both 1 (g v.1) s) =ᶠ[𝓝 v.2]
          (fun s => hestenes4 (fun t => g v.1 (1 - t)) (1 - s)) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hv2) fun x (hx : (1 / 4 : ℝ) < x) =>
          hestenes4Both_eq_right (by linarith)
      exact iteratedDerivWithin_congr_nhds hset hfn j
    exact hcont_R.congr_of_eventuallyEq heq_ev (heq_ev.self_of_nhdsWithin hw)

/-! ### Section 2: Strict positivity of `softV0` and `X`-continuity of `softG0W` -/

/-- At `u = 0` with `Z > 0`, `weberV0sym Z Z' 0 = exp(-(Z/2) Z') > 0`. -/
lemma weberV0sym_at_zero {Z Z' : ℝ} (hZ : 0 < Z) :
    weberV0sym Z Z' 0 = Real.exp (-(Z / 2 * Z')) := by
  have hΩ : 0 < Z / 2 := by linarith
  have hq : weberQ0 Z 0 = (Z / 2) ^ 2 := by unfold weberQ0; ring
  have hqpos : 0 < weberQ0 Z 0 := by rw [hq]; positivity
  have hsqrt : Real.sqrt (weberQ0 Z 0) = Z / 2 := by rw [hq, Real.sqrt_sq hΩ.le]
  have hA : weberA0 Z Z' 0 = Real.cosh (Z / 2 * Z') := by
    unfold weberA0; rw [weberFlowA_pos hqpos, hsqrt]
  have hB : weberB0 Z Z' 0 = Real.sinh (Z / 2 * Z') / (Z / 2) := by
    unfold weberB0; rw [weberFlowB_pos hqpos, hsqrt]
  unfold weberV0sym
  rw [hA, hB]
  have h1 : Z * (Real.sinh (Z / 2 * Z') / (Z / 2)) / 2 = Real.sinh (Z / 2 * Z') := by
    field_simp [hZ.ne']
  rw [h1, Real.cosh_eq, Real.sinh_eq]
  ring

/-- Uniform strict positivity of `softV0` on `[0, uc μ - η / 2]`. -/
theorem softV0_pos_on {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hR : PrincipalReg F K 4)
    {η δ0 Fstar : ℝ} (hη : 0 < η) (hδ0 : 0 < δ0) (hFstar : 0 < Fstar)
    (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (huc_in : ∀ μ ∈ K, 0 < uc μ - η / 2 ∧ uc μ - η / 2 < F.L)
    (hgeom : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
      Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0 ∧ 0 < X - F.B 0 μ u) :
    ∃ vlo : ℝ, 0 < vlo ∧ ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 →
      ∀ u ∈ Icc 0 (uc μ - η / 2), vlo ≤ softV0 F uc η Fstar μ X u := by
  have hR2 : PrincipalReg F K 2 := principalReg_mono hR (by norm_num)
  have hR3 : PrincipalReg F K 3 := principalReg_mono hR (by norm_num)
  obtain ⟨cF, CY, M4, hcF, hCY, hM4, hYforb, _, hYcont, hYcd4, _⟩ :=
    softWeberY_c4_bound F hK hH hR hη hδ0 hFstar uc huc_spec huc_in hgeom
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  have hhi_cont : ContinuousOn F.bandHi K := continuousOn_bandHi_of_uc F hR2 uc huc_cont huc_spec
  have hDom : IsCompact (softDomain F K uc η δ0) :=
    isCompact_softDomain F hK uc η δ0 huc_cont hhi_cont huc_in
  rcases K.eq_empty_or_nonempty with rfl | ⟨μ_ne, hμ_ne⟩
  · exact ⟨1, one_pos, fun _ hμ => hμ.elim⟩
  have hCY_pos : 0 < CY := by
    have h1 := hYforb μ_ne hμ_ne (F.bandHi μ_ne) (by simp [hδ0.le]) 0 ⟨le_rfl, (huc_in μ_ne hμ_ne).1.le⟩
    linarith [h1.2.1, h1.2.2]
  -- Uniform lower bound `-Tfun ≥ cT > 0` on `softDomain`
  have hT_cont : ContinuousOn (fun p : Par × ℝ × ℝ =>
      -Tfun F.L (F.G 0 p.1) (F.B 0 p.1) p.2.1 p.2.2) (softDomain F K uc η δ0) := by
    have hG0 : ContinuousOn (fun p : Par × ℝ × ℝ => F.G 0 p.1 p.2.2) (softDomain F K uc η δ0) := by
      have h0 := hR.1.2 0 (Nat.zero_le _)
      simp only [iteratedDerivWithin_zero] at h0
      exact h0.comp (continuous_fst.continuousOn.prodMk (continuous_snd.comp continuous_snd).continuousOn)
        (fun p hp => ⟨hp.1, hp.2.2.1, hp.2.2.2.trans (huc_in p.1 hp.1).2.le⟩)
    have hB0 : ContinuousOn (fun p : Par × ℝ × ℝ => F.B 0 p.1 p.2.2) (softDomain F K uc η δ0) := by
      have h0 := hR.2.2 0 (Nat.zero_le _)
      simp only [iteratedDerivWithin_zero] at h0
      exact h0.comp (continuous_fst.continuousOn.prodMk (continuous_snd.comp continuous_snd).continuousOn)
        (fun p hp => ⟨hp.1, hp.2.2.1, hp.2.2.2.trans (huc_in p.1 hp.1).2.le⟩)
    unfold Tfun E0
    exact ((continuousOn_const.mul
      (((continuous_snd.comp continuous_snd).continuousOn.mul
        (continuousOn_const.sub (continuous_snd.comp continuous_snd).continuousOn)).mul hG0)).sub
      (((continuous_fst.comp continuous_snd).continuousOn.sub hB0).pow 2)).neg
  have hDom_ne : (softDomain F K uc η δ0).Nonempty :=
    ⟨(μ_ne, F.bandHi μ_ne, 0), hμ_ne, by simp [hδ0.le], le_rfl, (huc_in μ_ne hμ_ne).1.le⟩
  obtain ⟨p0, hp0, hminT⟩ := hDom.exists_isMinOn hDom_ne hT_cont
  set cT : ℝ := -Tfun F.L (F.G 0 p0.1) (F.B 0 p0.1) p0.2.1 p0.2.2
  have hcT : 0 < cT := neg_pos.mpr (hgeom p0.1 hp0.1 p0.2.1 hp0.2.1 p0.2.2 hp0.2.2).1
  set vlo : ℝ := Real.sqrt cT / CY
  have hvlo : 0 < vlo := div_pos (Real.sqrt_pos.mpr hcT) hCY_pos
  obtain ⟨g, hHg⟩ := hH
  refine ⟨vlo, hvlo, fun μ hμ X hX u hu => ?_⟩
  set u2 : ℝ := uc μ - η / 2
  have hu2in := huc_in μ hμ
  -- `|softV0 v| ≥ vlo` on `Icc 0 u2`
  have hV_eq : ∀ v : ℝ, softV0 F uc η Fstar μ X v =
      bulkP0Ext F μ v * weberV0sym (softWeberYExt F uc η Fstar μ X v)
        (deriv (softWeberYExt F uc η Fstar μ X) v) v := fun v => by
    unfold softV0; exact V0fun_weber (fun s _ => bulkP0Ext F μ s) (softWeberYExt F uc η Fstar μ X) v
  have habs_ge : ∀ v ∈ Icc 0 u2, vlo ≤ |softV0 F uc η Fstar μ X v| := by
    intro v hv
    have hL := softWeberLanger_eq F ⟨g, hHg⟩ hR hFstar uc huc_in hgeom hμ hX
      (hYcd4 μ hμ X hX).1
      (fun w hw => ⟨by linarith [(hYforb μ hμ X hX w hw).1], (hYforb μ hμ X hX w hw).2.1⟩) hv
    have hsq := V0_sq_mul_of_langer hL
    have hGpos : 0 < F.G 0 μ v := lt_of_lt_of_le (hHg μ hμ).gstar_pos
      ((hHg μ hμ).G0_lb v ⟨hv.1, hv.2.trans hu2in.2.le⟩)
    have hvL : v < F.L := lt_of_le_of_lt hv.2 hu2in.2
    have hP0sq : bulkP0Ext F μ v ^ 2 = (F.L - v) * F.G 0 μ v := by
      rw [bulkP0Ext_eq F μ hv.1, Real.sq_sqrt (mul_nonneg (by linarith) hGpos.le)]
    have hT_eq : softV0 F uc η Fstar μ X v ^ 2 * (softWeberYExt F uc η Fstar μ X v ^ 2 - 4 * v) =
        -Tfun F.L (F.G 0 μ) (F.B 0 μ) X v := by
      rw [hV_eq v]; unfold Tfun E0
      rw [mul_assoc v, ← hP0sq]
      linarith [hsq]
    have hYeq : softWeberYExt F uc η Fstar μ X v = softWeberY F uc η Fstar μ X v :=
      hestenes4Both_eq_on hv
    have hYbd := hYforb μ hμ X hX v hv
    have hdiff_le : softWeberYExt F uc η Fstar μ X v ^ 2 - 4 * v ≤ CY ^ 2 := by
      rw [hYeq]
      have : softWeberY F uc η Fstar μ X v ^ 2 ≤ CY ^ 2 :=
        pow_le_pow_left₀ hYbd.2.1.le hYbd.2.2 2
      linarith [hv.1]
    have hT_ge : cT ≤ -Tfun F.L (F.G 0 μ) (F.B 0 μ) X v := isMinOn_iff.mp hminT (μ, X, v) ⟨hμ, hX, hv⟩
    have hVsq : cT ≤ softV0 F uc η Fstar μ X v ^ 2 * CY ^ 2 := by
      calc cT ≤ softV0 F uc η Fstar μ X v ^ 2 * (softWeberYExt F uc η Fstar μ X v ^ 2 - 4 * v) := by linarith
        _ ≤ softV0 F uc η Fstar μ X v ^ 2 * CY ^ 2 :=
            mul_le_mul_of_nonneg_left hdiff_le (sq_nonneg _)
    have hVsq' : vlo ^ 2 ≤ softV0 F uc η Fstar μ X v ^ 2 := by
      dsimp only [vlo]
      rw [div_pow, Real.sq_sqrt hcT.le, div_le_iff₀ (sq_pos_of_pos hCY_pos)]
      exact hVsq
    have h1 : |vlo| ≤ |softV0 F uc η Fstar μ X v| := sq_le_sq.mp hVsq'
    rwa [abs_of_pos hvlo] at h1
  -- `softV0 0 > 0`
  have hV0_pos : 0 < softV0 F uc η Fstar μ X 0 := by
    rw [hV_eq 0]
    have hP0 : 0 < bulkP0Ext F μ 0 := by
      rw [bulkP0Ext_eq F μ le_rfl]
      exact Real.sqrt_pos.mpr (mul_pos (by linarith [F.L_pos])
        (lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb 0 ⟨le_rfl, F.L_pos.le⟩)))
    have hY0 : 0 < softWeberYExt F uc η Fstar μ X 0 := by
      unfold softWeberYExt
      rw [hestenes4Both_eq_on ⟨le_rfl, hu2in.1.le⟩]
      exact (hYforb μ hμ X hX 0 ⟨le_rfl, hu2in.1.le⟩).2.1
    rw [weberV0sym_at_zero hY0]
    exact mul_pos hP0 (Real.exp_pos _)
  -- Continuity of `softV0` on `Icc 0 u2`
  have hu2_pos : 0 < u2 := hu2in.1
  have hYext_cd : ∀ v ∈ Icc 0 u2, ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (softWeberYExt F uc η Fstar μ X) v :=
    (hestenes4Both_c4_bsb hu2_pos hM4 (hYcd4 μ hμ X hX).1 (hYcd4 μ hμ X hX).2
      (by linarith) (by linarith)).1
  have hV_cont : ContinuousOn (softV0 F uc η Fstar μ X) (Icc 0 u2) := by
    have hP0_c : ContinuousOn (bulkP0Ext F μ) (Icc 0 u2) := by
      have h1 : ContinuousOn (fun v => Real.sqrt ((F.L - v) * F.G 0 μ v)) (Icc 0 u2) :=
        ((continuousOn_const.sub continuousOn_id).mul
          ((hR.1.1 μ hμ).continuousOn.mono (Icc_subset_Icc le_rfl hu2in.2.le))).sqrt
      exact h1.congr fun v hv => bulkP0Ext_eq F μ hv.1
    have hVs_c : ContinuousOn (fun v => weberV0sym (softWeberYExt F uc η Fstar μ X v)
        (deriv (softWeberYExt F uc η Fstar μ X) v) v) (Icc 0 u2) := fun v hv =>
      (weberV0sym_contDiffAt (n := 0) ((hYext_cd v hv).of_le (by norm_num))).continuousAt.continuousWithinAt
    exact (hP0_c.mul hVs_c).congr fun v _ => hV_eq v
  -- IVT gives `softV0 u > 0`, hence `softV0 u ≥ vlo`
  have hVu_pos : 0 < softV0 F uc η Fstar μ X u := by
    by_contra hle
    push Not at hle
    have h0mem : (0 : ℝ) ∈ Icc (softV0 F uc η Fstar μ X u) (softV0 F uc η Fstar μ X 0) :=
      ⟨hle, hV0_pos.le⟩
    obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc' hu.1 (hV_cont.mono (Icc_subset_Icc le_rfl hu.2)) h0mem
    have hge := habs_ge v ⟨hv.1, hv.2.trans hu.2⟩
    rw [hv0, abs_zero] at hge
    linarith
  have hge := habs_ge u hu
  rwa [abs_of_pos hVu_pos] at hge

/-- For fixed `μ ∈ K` and `u ∈ Icc 0 (uc μ - η / 2)`, `X ↦ softG0W μ X u` is continuous on
`Icc (F.bandHi μ - δ0) (F.bandHi μ + δ0)`. -/
lemma softG0W_continuousOn_X {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hR : PrincipalReg F K 4)
    {η δ0 Fstar : ℝ} (hη : 0 < η) (hδ0 : 0 < δ0) (hFstar : 0 < Fstar)
    (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (huc_in : ∀ μ ∈ K, 0 < uc μ - η / 2 ∧ uc μ - η / 2 < F.L)
    (hgeom : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
      Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0 ∧ 0 < X - F.B 0 μ u)
    {μ : Par} (hμ : μ ∈ K) {u : ℝ} (hu : u ∈ Icc 0 (uc μ - η / 2)) :
    ContinuousOn (fun X => softG0W F uc η Fstar μ X u) (Icc (F.bandHi μ - δ0) (F.bandHi μ + δ0)) := by
  have hR3 : PrincipalReg F K 3 := principalReg_mono hR (by norm_num)
  obtain ⟨cF, CY, M4, hcF, _, hM4, hYforb, _, hYcont, hYcd4, _⟩ :=
    softWeberY_c4_bound F hK hH hR hη hδ0 hFstar uc huc_spec huc_in hgeom
  obtain ⟨vlo, hvlo, hVpos⟩ := softV0_pos_on F hK hH hR hη hδ0 hFstar uc huc_spec huc_in hgeom
  set Jx : Set ℝ := Icc (F.bandHi μ - δ0) (F.bandHi μ + δ0)
  have hXabs : ∀ X ∈ Jx, |X - F.bandHi μ| ≤ δ0 := fun X hX =>
    abs_le.mpr ⟨by linarith [hX.1], by linarith [hX.2]⟩
  have hYX : ContinuousOn (fun X => softWeberY F uc η Fstar μ X u) Jx :=
    hYcont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
      (fun X hX => ⟨hμ, hXabs X hX, hu⟩)
  -- Explicit formula for `deriv (softWeberYExt μ X) u`
  have hY'eq : ∀ X ∈ Jx, deriv (softWeberYExt F uc η Fstar μ X) u =
      2 * (Real.log (softWeberY F uc η Fstar μ X u + Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u)) -
        Real.log 2 - Real.log (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u +
          Real.sqrt (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u ^ 2 - u))) /
        Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u) := by
    intro X hX
    have hYc : ContinuousOn (softWeberY F uc η Fstar μ X) (Icc 0 (uc μ - η / 2)) :=
      hYcont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        (fun v hv => ⟨hμ, hXabs X hX, hv⟩)
    have hd := softWeberY_hasDerivWithinAt F hH hR3 hFstar uc huc_in hgeom hμ (hXabs X hX) hYc hu
    have hcd := (hestenes4Both_c4_bsb (huc_in μ hμ).1 hM4 (hYcd4 μ hμ X (hXabs X hX)).1
      (hYcd4 μ hμ X (hXabs X hX)).2 (by linarith [(huc_in μ hμ).1]) (by linarith [(huc_in μ hμ).1])).1 u hu
    have hdiff : DifferentiableAt ℝ (softWeberYExt F uc η Fstar μ X) u :=
      hcd.differentiableAt (by norm_num)
    have hdw := hdiff.hasDerivAt.hasDerivWithinAt (s := Icc 0 (uc μ - η / 2))
    have hdw' := hdw.congr (fun v hv => (hestenes4Both_eq_on hv).symm) (hestenes4Both_eq_on hu).symm
    rw [← hdw'.derivWithin (uniqueDiffOn_Icc (huc_in μ hμ).1 u hu),
      hd.derivWithin (uniqueDiffOn_Icc (huc_in μ hμ).1 u hu)]
  obtain ⟨g, hHg⟩ := hH
  have hGpos : 0 < F.G 0 μ u := lt_of_lt_of_le (hHg μ hμ).gstar_pos
    ((hHg μ hμ).G0_lb u ⟨hu.1, hu.2.trans (huc_in μ hμ).2.le⟩)
  have hLG_pos : 0 < (F.L - u) * F.G 0 μ u := mul_pos (by linarith [hu.2, (huc_in μ hμ).2]) hGpos
  have ha_c : ContinuousOn (fun X => softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u) Jx :=
    (continuousOn_id.sub continuousOn_const).div_const _
  have hY'c : ContinuousOn (fun X => deriv (softWeberYExt F uc η Fstar μ X) u) Jx := by
    have hnum : ContinuousOn (fun X =>
        2 * (Real.log (softWeberY F uc η Fstar μ X u + Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u)) -
          Real.log 2 - Real.log (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u +
            Real.sqrt (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u ^ 2 - u)))) Jx := by
      refine continuousOn_const.mul ((((hYX.add ((hYX.pow 2).sub continuousOn_const).sqrt).log ?_).sub
        continuousOn_const).sub ((ha_c.add ((ha_c.pow 2).sub continuousOn_const).sqrt).log ?_))
      · intro X hX
        have hYp := (hYforb μ hμ X (hXabs X hX) u hu).2.1
        exact (by positivity : 0 < softWeberY F uc η Fstar μ X u +
          Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u)).ne'
      · intro X hX
        have h1 := (softPhysA_pos_and_sq_gt (lt_of_le_of_lt hu.2 (huc_in μ hμ).2) hGpos
          (hgeom μ hμ X (hXabs X hX) u hu).1 (hgeom μ hμ X (hXabs X hX) u hu).2).1
        exact (by positivity : 0 < softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u +
          Real.sqrt (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u ^ 2 - u)).ne'
    have hden : ContinuousOn (fun X => Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u)) Jx :=
      ((hYX.pow 2).sub continuousOn_const).sqrt
    refine (hnum.div hden fun X hX => ?_).congr fun X hX => hY'eq X hX
    have h1 := (hYforb μ hμ X (hXabs X hX) u hu).1
    exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have hV_c : ContinuousOn (fun X => softV0 F uc η Fstar μ X u) Jx := by
    have hYext_c : ContinuousOn (fun X => softWeberYExt F uc η Fstar μ X u) Jx :=
      hYX.congr fun X _ => hestenes4Both_eq_on hu
    have h3 : ContinuousOn (fun X => ![softWeberYExt F uc η Fstar μ X u,
        deriv (softWeberYExt F uc η Fstar μ X) u, u]) Jx := by
      refine continuousOn_pi.mpr fun i => ?_
      fin_cases i
      · exact hYext_c
      · exact hY'c
      · exact continuousOn_const
    have hVs : ContinuousOn (fun X => weberV0sym (softWeberYExt F uc η Fstar μ X u)
        (deriv (softWeberYExt F uc η Fstar μ X) u) u) Jx := by
      have hcomp := (contDiff_weberV0sym (n := 0)).continuous.comp_continuousOn h3
      exact hcomp.congr fun X _ => by simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact (continuousOn_const.mul hVs).congr fun X _ => by
      unfold softV0; exact V0fun_weber (fun s _ => bulkP0Ext F μ s) (softWeberYExt F uc η Fstar μ X) u
  exact (continuousOn_const.div hV_c fun X hX => (lt_of_lt_of_le hvlo (hVpos μ hμ X (hXabs X hX) u hu)).ne').sqrt

/-! ### Section 3: Uniform Weber model bounds via finite cover of compact `K` -/

/-- Local uniform Weber model bounds on a small neighborhood `{μ ∈ K | |uc μ - uc μ0| ≤ ε0}`
of a fixed `μ0 ∈ K`. -/
private lemma softWeber_model_uniform_local {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hR : PrincipalReg F K 4)
    {η δ0 Fstar : ℝ} (_hη : 0 < η) (_hδ0 : 0 < δ0) (_hFstar : 0 < Fstar)
    (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (huc_in : ∀ μ ∈ K, 0 < uc μ - η / 2 ∧ uc μ - η / 2 < F.L)
    (_hgeom : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
      Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0 ∧ 0 < X - F.B 0 μ u)
    {u2lo u2hi vlo : ℝ} (hu2lo : 0 < u2lo) (hu2hi : u2hi < F.L) (hvlo : 0 < vlo)
    (hu2_bd : ∀ μ ∈ K, u2lo ≤ uc μ - η / 2 ∧ uc μ - η / 2 ≤ u2hi)
    (hV_on : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2), vlo ≤ softV0 F uc η Fstar μ X u)
    (hYt4 : JetFam {p : Par × ℝ | p.1 ∈ K ∧ |p.2 - F.bandHi p.1| ≤ δ0} (Icc 0 1) 4
      (fun p t => softWeberY F uc η Fstar p.1 p.2 (t * (uc p.1 - η / 2))))
    {μ0 : Par} (hμ0 : μ0 ∈ K) :
    ∃ ε0 Bg Bp cg C1 C2 δ : ℝ, 0 < ε0 ∧ 0 < δ ∧ 0 < cg ∧
      ε0 ≤ min (u2lo / 128) ((F.L - u2hi) / 128) ∧
      (∀ μ ∈ K, |uc μ - uc μ0| ≤ ε0 → ∀ X, |X - F.bandHi μ| ≤ δ0 →
        ∀ u ∈ Icc (-(2 * ε0)) (uc μ - η / 2 + 2 * ε0),
          cg ≤ softG0W F uc η Fstar μ X u ∧ softG0W F uc η Fstar μ X u ≤ Bg) ∧
      (∀ μ ∈ K, |uc μ - uc μ0| ≤ ε0 → ∀ X, |X - F.bandHi μ| ≤ δ0 →
        ∀ u ∈ Icc (-(ε0 / 2)) (uc μ - η / 2 + ε0 / 2), ∀ h : ℝ, |h| < δ → ∀ i j,
          |weberPiP (softWeberYExt F uc η Fstar μ X) u h i j| ≤ Bp ∧
          |weberPiM (softWeberYExt F uc η Fstar μ X) u h i j| ≤ Bp) ∧
      (∀ μ ∈ K, |uc μ - uc μ0| ≤ ε0 → ∀ X, |X - F.bandHi μ| ≤ δ0 →
        ∀ u ∈ Icc 0 (uc μ - η / 2), ∀ h : ℝ, |h| < δ → ∀ k : Fin 2,
          |defectRow (fun s _ => bulkP0Ext F μ s) (fun u _ => softQQ0 F uc η Fstar μ X u)
            (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
            (weberPiP (softWeberYExt F uc η Fstar μ X)) (weberPiM (softWeberYExt F uc η Fstar μ X)) u h k| ≤
            C1 * |h| ^ 2) ∧
      (∀ μ ∈ K, |uc μ - uc μ0| ≤ ε0 → ∀ X, |X - F.bandHi μ| ≤ δ0 →
        ∀ s ∈ Icc (-(ε0 / 2)) (uc μ - η / 2 + ε0 / 2), ∀ h : ℝ, |h| < δ →
          |Fcas (fun s _ => bulkP0Ext F μ s) (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
            (weberPiM (softWeberYExt F uc η Fstar μ X)) s h - 1| ≤ C2 * |h| ^ 2) := by
  have hR2 : PrincipalReg F K 2 := principalReg_mono hR (by norm_num)
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  have hhi_cont : ContinuousOn F.bandHi K := continuousOn_bandHi_of_uc F hR2 uc huc_cont huc_spec
  set c0 : ℝ := uc μ0 - η / 2
  have hc0_bd := hu2_bd μ0 hμ0
  set r : ℝ := min (u2lo / 128) ((F.L - u2hi) / 128)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hr_lo : r ≤ u2lo / 128 := min_le_left _ _
  have hr_hi : r ≤ (F.L - u2hi) / 128 := min_le_right _ _
  -- Compact neighborhood `K0` of `μ0` of radius `r`, and `S0` over `K0`
  let K0 : Set Par := {μ ∈ K | |uc μ - uc μ0| ≤ r}
  have hK0_c : IsCompact K0 := isCompact_sep_le hK (f := fun μ => |uc μ - uc μ0|) (huc_cont.sub continuousOn_const).abs r
  let S0 : Set (Par × ℝ) := {p | p.1 ∈ K0 ∧ |p.2 - F.bandHi p.1| ≤ δ0}
  have hS0_sub : S0 ⊆ {p : Par × ℝ | p.1 ∈ K ∧ |p.2 - F.bandHi p.1| ≤ δ0} := fun p hp => ⟨hp.1.1, hp.2⟩
  have hS0_c : IsCompact S0 := by
    have hhi0 : ContinuousOn F.bandHi K0 := hhi_cont.mono (fun _ h => h.1)
    obtain ⟨Mhi, hMhi⟩ := hK0_c.exists_bound_of_continuousOn hhi0
    let Box : Set (Par × ℝ) := K0 ×ˢ Icc (-(|Mhi| + δ0)) (|Mhi| + δ0)
    have hBox_c : IsCompact Box := hK0_c.prod isCompact_Icc
    have hcont : ContinuousOn (fun p : Par × ℝ => |p.2 - F.bandHi p.1|) Box :=
      (continuousOn_snd.sub (hhi0.comp continuous_fst.continuousOn (fun p (hp : p ∈ Box) => hp.1))).abs
    have heq : S0 = {p ∈ Box | |p.2 - F.bandHi p.1| ≤ δ0} := by
      ext p; constructor
      · intro hp
        have h1 : |F.bandHi p.1| ≤ Mhi := by simpa [Real.norm_eq_abs] using hMhi p.1 hp.1
        have h2 : |p.2| ≤ |Mhi| + δ0 := by
          calc |p.2| = |(p.2 - F.bandHi p.1) + F.bandHi p.1| := by ring_nf
            _ ≤ |p.2 - F.bandHi p.1| + |F.bandHi p.1| := abs_add_le _ _
            _ ≤ δ0 + |Mhi| := add_le_add hp.2 (h1.trans (le_abs_self _))
            _ = |Mhi| + δ0 := add_comm _ _
        exact ⟨⟨hp.1, abs_le.mp h2⟩, hp.2⟩
      · intro hp; exact ⟨hp.1.1, hp.2⟩
    rw [heq]
    exact isCompact_sep_le hBox_c hcont δ0
  -- Fixed interval `E0 = Icc (-(4 * r)) (c0 + 4 * r)`
  have hc0_pos : 0 < c0 := lt_of_lt_of_le hu2lo hc0_bd.1
  let E0 : Set ℝ := Icc (-(4 * r)) (c0 + 4 * r)
  have hE0_lt : -(4 * r) < c0 + 4 * r := by linarith
  have hE0 : UniqueDiffOn ℝ E0 := uniqueDiffOn_Icc hE0_lt
  -- Unit two-sided Hestenes extension of `Yt` is `JetFam` on `Eunit = Icc (-(1/16)) (1 + 1/16)`
  let Eunit : Set ℝ := Icc (-(1 / 16 : ℝ)) (1 + 1 / 16)
  have hEunit : UniqueDiffOn ℝ Eunit := uniqueDiffOn_Icc (by norm_num)
  have hYunit : JetFam S0 Eunit 4 (fun p s =>
      hestenes4Both 1 (fun t => softWeberY F uc η Fstar p.1 p.2 (t * (uc p.1 - η / 2))) s) :=
    jetFam_mono_param (jetFam_hestenes4Both_unit hYt4) hS0_sub
  -- Map `(p, u) ↦ u / (uc p.1 - η / 2)` sends `S0 × E0` into `Ioo (-(1/16)) (1 + 1/16)`
  let T : Par × ℝ → ℝ := fun p => uc p.1 - η / 2
  have hTc : ContinuousOn T S0 :=
    ((huc_cont.mono fun _ (h : _ ∈ K0) => h.1).comp continuous_fst.continuousOn (fun p (hp : p ∈ S0) => hp.1)).sub
      continuousOn_const
  have hT_bd : ∀ p ∈ S0, u2lo ≤ T p ∧ T p ≤ u2hi ∧ |T p - c0| ≤ r := fun p hp =>
    ⟨(hu2_bd p.1 hp.1.1).1, (hu2_bd p.1 hp.1.1).2, by
      dsimp only [T, c0]; rw [show uc p.1 - η / 2 - (uc μ0 - η / 2) = uc p.1 - uc μ0 by ring]; exact hp.1.2⟩
  have hdiv_in : ∀ p ∈ S0, ∀ u ∈ E0, -(1 / 16 : ℝ) < u / T p ∧ u / T p < 1 + 1 / 16 := by
    intro p hp u hu
    have hTp := hT_bd p hp
    have hTpos : 0 < T p := lt_of_lt_of_le hu2lo hTp.1
    have hc0_le : c0 ≤ T p + r := by linarith [(abs_le.mp hTp.2.2).1]
    constructor
    · rw [lt_div_iff₀ hTpos]; linarith [hu.1, hTp.1, hr_lo]
    · rw [div_lt_iff₀ hTpos]; linarith [hu.2, hc0_le, hTp.1, hr_lo]
  -- `softWeberYExt` is `JetFam S0 E0 4` and `ContDiffAt ℝ 4` on `E0`
  have hYext_eq : ∀ p ∈ S0, ∀ u : ℝ, softWeberYExt F uc η Fstar p.1 p.2 u =
      hestenes4Both 1 (fun t => softWeberY F uc η Fstar p.1 p.2 (t * T p)) (u / T p) := by
    intro p hp u
    have hTpos : 0 < T p := lt_of_lt_of_le hu2lo (hT_bd p hp).1
    unfold softWeberYExt
    have hfn : softWeberY F uc η Fstar p.1 p.2 = fun v =>
        (fun t => softWeberY F uc η Fstar p.1 p.2 (t * T p)) (v / T p) := by
      ext v; simp [div_mul_cancel₀ _ hTpos.ne']
    conv_lhs => rw [hfn]
    dsimp only [T]
    exact hestenes4Both_rescale (T := uc p.1 - η / 2) hTpos
      (fun t => softWeberY F uc η Fstar p.1 p.2 (t * (uc p.1 - η / 2))) u
  have hJY : JetFam S0 E0 4 (fun p u => softWeberYExt F uc η Fstar p.1 p.2 u) := by
    have hscale : ∀ (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c), ContDiffOn ℝ 4 f Eunit →
        (∀ u ∈ E0, u / c ∈ Eunit) → ∀ k ≤ 4, ∀ u ∈ E0,
          iteratedDerivWithin k (fun v => f (v / c)) E0 u = c⁻¹ ^ k * iteratedDerivWithin k f Eunit (u / c) := by
      intro f c hc hf hmaps k hk
      induction k with
      | zero => intro u _; simp [iteratedDerivWithin_zero]
      | succ k ih =>
        intro u hu
        have hfk : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f Eunit := hf.of_le (by exact_mod_cast hk)
        have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k f Eunit) Eunit :=
          hfk.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self k) hEunit
        have hm : HasDerivWithinAt (fun v : ℝ => v / c) c⁻¹ E0 u := by
          simpa [div_eq_mul_inv] using (hasDerivWithinAt_id u E0).mul_const c⁻¹
        have h1 := ((hdiff (u / c) (hmaps u hu)).hasDerivWithinAt.comp u hm
          (show Set.MapsTo (fun v => v / c) E0 Eunit from hmaps)).const_mul (c⁻¹ ^ k)
        have h2 := h1.congr (fun v hv => ih (by omega) v hv) (ih (by omega) u hu)
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, h2.derivWithin (hE0 u hu)]
        ring
    have hJ0 : JetFam S0 E0 4
        (fun p u => hestenes4Both 1 (fun t => softWeberY F uc η Fstar p.1 p.2 (t * T p)) (u / T p)) := by
      refine ⟨fun p hp => (hYunit.1 p hp).comp (contDiffOn_id.div_const (T p))
        (fun u hu => ⟨(hdiv_in p hp u hu).1.le, (hdiv_in p hp u hu).2.le⟩), fun j hj => ?_⟩
      have hTc_fst : ContinuousOn (fun w : (Par × ℝ) × ℝ => T w.1) (S0 ×ˢ E0) :=
        hTc.comp continuous_fst.continuousOn (fun w (hw : w ∈ S0 ×ˢ E0) => hw.1)
      have hTne : ∀ w ∈ S0 ×ˢ E0, T w.1 ≠ 0 := fun w hw => (lt_of_lt_of_le hu2lo (hT_bd w.1 hw.1).1).ne'
      have hcont : ContinuousOn (fun w : (Par × ℝ) × ℝ =>
          (T w.1)⁻¹ ^ j * iteratedDerivWithin j (fun s =>
            hestenes4Both 1 (fun t => softWeberY F uc η Fstar w.1.1 w.1.2 (t * T w.1)) s) Eunit (w.2 / T w.1))
          (S0 ×ˢ E0) :=
        ((hTc_fst.inv₀ hTne).pow j).mul
          ((hYunit.2 j hj).comp
            (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.div hTc_fst hTne))
            (fun w (hw : w ∈ S0 ×ˢ E0) => ⟨hw.1, (hdiv_in w.1 hw.1 w.2 hw.2).1.le, (hdiv_in w.1 hw.1 w.2 hw.2).2.le⟩))
      exact hcont.congr fun w hw => hscale _ (T w.1) (lt_of_lt_of_le hu2lo (hT_bd w.1 hw.1).1)
        (hYunit.1 w.1 hw.1) (fun u hu => ⟨(hdiv_in w.1 hw.1 u hu).1.le, (hdiv_in w.1 hw.1 u hu).2.le⟩) j hj w.2 hw.2
    exact hJ0.congr (fun p hp u _ => (hYext_eq p hp u).symm)
  have hYcd : ∀ p ∈ S0, ∀ u ∈ E0, ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (softWeberYExt F uc η Fstar p.1 p.2) u := by
    intro p hp u hu
    have hTpos : 0 < T p := lt_of_lt_of_le hu2lo (hT_bd p hp).1
    have hmem : Eunit ∈ 𝓝 (u / T p) := Icc_mem_nhds (hdiv_in p hp u hu).1 (hdiv_in p hp u hu).2
    have h1 := ((hYunit.1 p hp).contDiffAt hmem).comp u (contDiffAt_id.div_const (T p))
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => hYext_eq p hp v)
  -- `bulkP0Ext` is `JetFam S0 E0 4` and `ContDiffAt ℝ 4` on `E0`
  set Thi : ℝ := (u2hi + F.L) / 2 with hThi_def
  have hThi0 : 0 < Thi := by rw [hThi_def]; linarith [hu2lo, hc0_bd.1, hc0_bd.2]
  have hThiL : Thi < F.L := by rw [hThi_def]; linarith
  have hc0_hi : c0 ≤ u2hi := hc0_bd.2
  have hE0_sub_P : E0 ⊆ Icc (-(Thi / 16)) Thi := fun u hu =>
    ⟨by rw [hThi_def]; linarith [hu.1, hr_lo, hc0_pos, hc0_hi],
     by rw [hThi_def]; linarith [hu.2, hr_hi, hc0_hi]⟩
  have hJP0 : JetFam S0 (Icc 0 Thi) 4 (fun p u => bulkP0 F p.1 u) := by
    have h1 := bulkP0_jetFam (Jlo := -(1 : ℝ)) (Jhi := 1) hH hR hThi0 hThiL
    -- `bulkP0` does not depend on `X`, so pull back from `K × Icc (-1) 1` via `(p, u) ↦ ((p.1, 0), u)`
    refine ⟨fun p hp => h1.1 (p.1, 0) ⟨hp.1.1, by norm_num⟩, fun j hj => ?_⟩
    have hmap : ContinuousOn (fun w : (Par × ℝ) × ℝ => ((w.1.1, (0 : ℝ)), w.2)) (S0 ×ˢ Icc 0 Thi) :=
      ((continuous_fst.comp continuous_fst).continuousOn.prodMk continuousOn_const).prodMk continuous_snd.continuousOn
    exact ((h1.2 j hj).comp hmap (fun w (hw : w ∈ S0 ×ˢ Icc 0 Thi) =>
      ⟨⟨hw.1.1.1, show (-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 by norm_num⟩, hw.2⟩)).congr fun _ _ => rfl
  have hJPx : JetFam S0 (Icc (-(Thi / 16)) Thi) 4 (fun p u => bulkP0Ext F p.1 u) :=
    jetFam_hestenes4 hThi0 hJP0
  have hJP : JetFam S0 E0 4 (fun p u => bulkP0Ext F p.1 u) :=
    hJPx.restrict (uniqueDiffOn_Icc (by linarith)) hE0 hE0_sub_P
  have hPcd : ∀ p ∈ S0, ∀ u ∈ E0, ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (bulkP0Ext F p.1) u := by
    intro p hp u hu
    have hmem : Icc (-(Thi / 16)) Thi ∈ 𝓝 u :=
      Icc_mem_nhds (by rw [hThi_def]; linarith [hu.1, hr_lo, hc0_pos, hc0_hi])
        (by rw [hThi_def]; linarith [hu.2, hr_hi, hc0_hi])
    exact (hJPx.1 p hp).contDiffAt hmem
  -- `softV0` and `softQQ0` as `JetFam` on `E0`
  have hderiv_Y : ∀ p ∈ S0, ∀ u ∈ E0,
      derivWithin (softWeberYExt F uc η Fstar p.1 p.2) E0 u = deriv (softWeberYExt F uc η Fstar p.1 p.2) u := by
    intro p hp u hu
    exact (((hYcd p hp u hu).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt (s := E0)).derivWithin
      (hE0 u hu)
  have hJV0 : JetFam S0 E0 3 (fun p u => softV0 F uc η Fstar p.1 p.2 u) := by
    have h1 := JetFam.mul hE0 3 (hJP.mono_order (by norm_num))
      (jetFam_comp_Y hE0 (k := 3) hJY (Θ := fun x : Fin 3 → ℝ => weberV0sym (x 0) (x 1) (x 2))
        contDiff_weberV0sym)
    exact h1.congr fun p hp u hu => by
      dsimp only
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hderiv_Y p hp u hu]
      exact (V0fun_weber (fun s _ => bulkP0Ext F p.1 s) (softWeberYExt F uc η Fstar p.1 p.2) u).symm
  have hJQ0 : JetFam S0 E0 0 (fun p u => softQQ0 F uc η Fstar p.1 p.2 u) := by
    have h1 := JetFam.mul hE0 0 (hJP.mono_order (by norm_num))
      (jetFam_comp_Y hE0 (k := 0) (hJY.mono_order (by norm_num))
        (Θ := fun x : Fin 3 → ℝ => weberLanger0 (x 0) (x 1) (x 2)) contDiff_weberLanger0)
    exact h1.congr fun p hp u hu => by
      dsimp only
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      unfold softQQ0; rw [hderiv_Y p hp u hu]
  have hVcd : ∀ p ∈ S0, ∀ u ∈ E0, ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (softV0 F uc η Fstar p.1 p.2) u := by
    intro p hp u hu
    exact V0fun_contDiffAt (n := 3) (pp := fun s _ => bulkP0Ext F p.1 s) (hYcd p hp u hu)
      ((hPcd p hp u hu).of_le (by exact_mod_cast (by norm_num : 3 ≤ 4)))
  obtain ⟨B1, hB1, hbV⟩ := bsb_of_jetFam hS0_c hE0_lt hJV0 hVcd
  -- Shrink `ε0` so that on `K0' = {μ ∈ K | |uc μ - uc μ0| ≤ ε0}` and `J0 = Icc (-(2 * ε0)) (c0 + 3 * ε0)`,
  -- every point is within `3 * ε0` of `Icc 0 (uc μ - η / 2)` and `softV0 ≥ vlo / 2 > 0`
  set ε0 : ℝ := min r (vlo / (8 * (B1 + 1)))
  have hε0 : 0 < ε0 := lt_min hr (div_pos hvlo (by positivity))
  have hε0_r : ε0 ≤ r := min_le_left _ _
  have hε0_v : 8 * ε0 * (B1 + 1) ≤ vlo := by
    have h1 : ε0 ≤ vlo / (8 * (B1 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  let K0' : Set Par := {μ ∈ K | |uc μ - uc μ0| ≤ ε0}
  let S0' : Set (Par × ℝ) := {p | p.1 ∈ K0' ∧ |p.2 - F.bandHi p.1| ≤ δ0}
  have hS0'_sub : S0' ⊆ S0 := fun p hp => ⟨⟨hp.1.1, hp.1.2.trans hε0_r⟩, hp.2⟩
  have hS0'_c : IsCompact S0' := by
    have heq : S0' = {p ∈ S0 | |uc p.1 - uc μ0| ≤ ε0} := by
      ext p; constructor
      · intro hp; exact ⟨hS0'_sub hp, hp.1.2⟩
      · intro hp; exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩
    rw [heq]
    exact isCompact_sep_le hS0_c
      ((huc_cont.comp continuous_fst.continuousOn (fun p (hp : p ∈ S0) => hp.1.1)).sub continuousOn_const).abs ε0
  let J0 : Set ℝ := Icc (-(2 * ε0)) (c0 + 3 * ε0)
  have hJ0_lt : -(2 * ε0) < c0 + 3 * ε0 := by linarith
  have hJ0 : UniqueDiffOn ℝ J0 := uniqueDiffOn_Icc hJ0_lt
  have hJ0_sub : J0 ⊆ E0 := fun u hu => ⟨by linarith [hu.1, hε0_r], by linarith [hu.2, hε0_r]⟩
  -- `softV0 ≥ vlo / 2` on `J0` for all `p ∈ S0'`
  have hV_lb : ∀ p ∈ S0', ∀ u ∈ J0, vlo / 2 ≤ softV0 F uc η Fstar p.1 p.2 u := by
    intro p hp u hu
    have hp0 := hS0'_sub hp
    have hu2_ge : c0 - ε0 ≤ T p := by
      have h1 := hp.1.2
      dsimp only [T, c0]
      linarith [(abs_le.mp h1).1]
    have hVlip : ∀ x ∈ E0, ∀ y ∈ E0,
        |softV0 F uc η Fstar p.1 p.2 x - softV0 F uc η Fstar p.1 p.2 y| ≤ B1 * |x - y| := by
      intro x hx y hy
      have hdiff : ∀ z ∈ E0, DifferentiableAt ℝ (softV0 F uc η Fstar p.1 p.2) z :=
        fun z hz => (hbV p hp0).diff z hz
      have hbdV : ∀ z ∈ E0, ‖deriv (softV0 F uc η Fstar p.1 p.2) z‖ ≤ B1 := fun z hz => by
        simpa [Real.norm_eq_abs] using (hbV p hp0).deriv.bdd z hz
      have hconv : Convex ℝ E0 := convex_Icc _ _
      have hlip := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hbdV hy hx
      simpa [Real.norm_eq_abs] using hlip
    by_cases hu0 : u < 0
    · have h0E : (0 : ℝ) ∈ E0 := ⟨by linarith, by linarith⟩
      have hd := hVlip u (hJ0_sub hu) 0 h0E
      have hV0 := hV_on p.1 hp.1.1 p.2 hp.2 0 ⟨le_rfl, (huc_in p.1 hp.1.1).1.le⟩
      have habs : |u - 0| ≤ 2 * ε0 := by rw [sub_zero, abs_of_neg hu0]; linarith [hu.1]
      have hle : |softV0 F uc η Fstar p.1 p.2 u - softV0 F uc η Fstar p.1 p.2 0| ≤ B1 * (2 * ε0) :=
        hd.trans (mul_le_mul_of_nonneg_left habs hB1)
      linarith [(abs_le.mp hle).1, hε0_v]
    · push Not at hu0
      by_cases hu2 : u ≤ T p
      · exact le_trans (by linarith) (hV_on p.1 hp.1.1 p.2 hp.2 u ⟨hu0, hu2⟩)
      · push Not at hu2
        have hTE : T p ∈ E0 := ⟨by linarith [hc0_pos, (hT_bd p hp0).1],
          by linarith [(abs_le.mp (hT_bd p hp0).2.2).2]⟩
        have hd := hVlip u (hJ0_sub hu) (T p) hTE
        have hVT := hV_on p.1 hp.1.1 p.2 hp.2 (T p) ⟨(huc_in p.1 hp.1.1).1.le, le_rfl⟩
        have habs : |u - T p| ≤ 4 * ε0 := by rw [abs_of_pos (by linarith)]; linarith [hu.2, hu2_ge]
        have hle : |softV0 F uc η Fstar p.1 p.2 u - softV0 F uc η Fstar p.1 p.2 (T p)| ≤ B1 * (4 * ε0) :=
          hd.trans (mul_le_mul_of_nonneg_left habs hB1)
        linarith [(abs_le.mp hle).1, hε0_v]
  -- `softG0W` is `JetFam S0' J0 3` and `BSB J0 3`
  have hJG0 : JetFam S0' J0 3 (fun p u => softG0W F uc η Fstar p.1 p.2 u) := by
    have hJV0' : JetFam S0' J0 3 (fun p u => softV0 F uc η Fstar p.1 p.2 u) :=
      JetFam.restrict (jetFam_mono_param hJV0 hS0'_sub) hE0 hJ0 hJ0_sub
    let Θ : (Fin 1 → ℝ) → ℝ := fun x => Real.sqrt (1 / x 0)
    let W : Set (Fin 1 → ℝ) := {x | 0 < x 0}
    have hW : IsOpen W := isOpen_lt continuous_const (continuous_apply 0)
    have hΘ : ContDiffOn ℝ 3 Θ W :=
      (contDiffOn_const.div (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1)).contDiffOn
        (fun x (hx : 0 < x 0) => hx.ne')).sqrt (fun x (hx : 0 < x 0) => (div_pos one_pos hx).ne')
    exact (JetFam.comp hJ0 3 hW hΘ (φ := fun _ => fun p u => softV0 F uc η Fstar p.1 p.2 u)
      (fun _ => hJV0')
      (fun p hp u hu => lt_of_lt_of_le (by linarith) (hV_lb p hp u hu))).congr
      fun _ _ _ _ => by dsimp only [Θ]; rfl
  have hGcd : ∀ p ∈ S0', ∀ u ∈ J0, ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (softG0W F uc η Fstar p.1 p.2) u := by
    intro p hp u hu
    have hVpos' : 0 < softV0 F uc η Fstar p.1 p.2 u := lt_of_lt_of_le (by linarith) (hV_lb p hp u hu)
    exact ((contDiffAt_const.div (hVcd p (hS0'_sub hp) u (hJ0_sub hu)) hVpos'.ne').sqrt
      (div_pos one_pos hVpos').ne')
  obtain ⟨BY, hBY0, hBY⟩ := bsb_of_jetFam hS0'_c hJ0_lt ((jetFam_mono_param hJY hS0'_sub).restrict hE0 hJ0 hJ0_sub)
    (fun p hp u hu => hYcd p (hS0'_sub hp) u (hJ0_sub hu))
  obtain ⟨BP, hBP0, hBP⟩ := bsb_of_jetFam hS0'_c hJ0_lt
    ((jetFam_mono_param (hJP.mono_order (by norm_num : 3 ≤ 4)) hS0'_sub).restrict hE0 hJ0 hJ0_sub)
    (fun p hp u hu => (hPcd p (hS0'_sub hp) u (hJ0_sub hu)).of_le (by exact_mod_cast (by norm_num : 3 ≤ 4)))
  obtain ⟨BG, hBG0, hBG⟩ := bsb_of_jetFam hS0'_c hJ0_lt hJG0 hGcd
  obtain ⟨BQ, hBQ0, hBQ⟩ := bsb_of_jetFam hS0'_c hJ0_lt ((jetFam_mono_param hJQ0 hS0'_sub).restrict hE0 hJ0 hJ0_sub)
    (fun p hp u hu => (((hPcd p (hS0'_sub hp) u (hJ0_sub hu)).of_le (by norm_num)).mul
      (weberLanger0_contDiffAt (n := 0) ((hYcd p (hS0'_sub hp) u (hJ0_sub hu)).of_le (by norm_num)))))
  set B : ℝ := max (max BY BP) (max BG BQ)
  have hB0 : 0 ≤ B := le_trans hBQ0 ((le_max_right _ _).trans (le_max_right _ _))
  have hBY' : ∀ p ∈ S0', BSB J0 4 B (softWeberYExt F uc η Fstar p.1 p.2) := fun p hp =>
    ⟨(hBY p hp).1, fun n hn u hu => ((hBY p hp).2 n hn u hu).trans ((le_max_left _ _).trans (le_max_left _ _))⟩
  have hBP' : ∀ p ∈ S0', BSB J0 3 B (bulkP0Ext F p.1) := fun p hp =>
    ⟨(hBP p hp).1, fun n hn u hu => ((hBP p hp).2 n hn u hu).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have hBG' : ∀ p ∈ S0', BSB J0 3 B (softG0W F uc η Fstar p.1 p.2) := fun p hp =>
    ⟨(hBG p hp).1, fun n hn u hu => ((hBG p hp).2 n hn u hu).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  have hBQ' : ∀ p ∈ S0', ∀ u ∈ J0, |softQQ0 F uc η Fstar p.1 p.2 u| ≤ B := fun p hp u hu =>
    ((hBQ p hp).bdd u hu).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Pointwise `weber_K0_engine` for each `p ∈ S0'`
  have hpt : ∀ p ∈ S0',
      (∀ k : Fin 2, ∃ C δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc 0 (T p), ∀ h : ℝ, |h| < δ →
        |defectRow (fun s _ => bulkP0Ext F p.1 s) (fun u _ => softQQ0 F uc η Fstar p.1 p.2 u)
          (fun u _ => softG0W F uc η Fstar p.1 p.2 u) (fun _ _ => 0)
          (weberPiP (softWeberYExt F uc η Fstar p.1 p.2)) (weberPiM (softWeberYExt F uc η Fstar p.1 p.2)) u h k| ≤
          C * |h| ^ 2) ∧
      (∃ C δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (-(ε0 / 2)) (T p + ε0 / 2), ∀ h : ℝ, |h| < δ →
        |Fcas (fun s _ => bulkP0Ext F p.1 s) (fun u _ => softG0W F uc η Fstar p.1 p.2 u) (fun _ _ => 0)
          (weberPiM (softWeberYExt F uc η Fstar p.1 p.2)) s h - 1| ≤ C * |h| ^ 2) := by
    intro p hp
    have hTsub : Icc (-(2 * ε0)) (T p + 2 * ε0) ⊆ J0 := fun u hu =>
      ⟨hu.1, by linarith [hu.2, (abs_le.mp hp.1.2).2]⟩
    exact weber_K0_engine (Y := softWeberYExt F uc η Fstar p.1 p.2) (pp0 := bulkP0Ext F p.1)
      (huc_in p.1 hp.1.1).1 hε0
      (fun u hu => hYcd p (hS0'_sub hp) u (hJ0_sub (hTsub hu)))
      (fun u hu => (hPcd p (hS0'_sub hp) u (hJ0_sub (hTsub hu))).of_le (by exact_mod_cast (by norm_num : 3 ≤ 4)))
      (fun u hu => lt_of_lt_of_le (by linarith) (hV_lb p hp u (hTsub hu)))
  -- Uniform `model_family_facts` on `S1` and `S2`
  let S1 : Set ((Par × ℝ) × ℝ) := {a | a.1 ∈ S0' ∧ a.2 ∈ Icc 0 (T a.1)}
  let S2 : Set ((Par × ℝ) × ℝ) := {a | a.1 ∈ S0' ∧ a.2 ∈ Icc (-(ε0 / 2)) (T a.1 + ε0 / 2)}
  have hS1_U : ∀ a ∈ S1, a.2 ∈ Icc (0 : ℝ) (c0 + ε0) := fun a ha =>
    ⟨ha.2.1, by linarith [ha.2.2, (abs_le.mp ha.1.1.2).2]⟩
  have hS2_U : ∀ a ∈ S2, a.2 ∈ Icc (-(ε0 / 2)) (c0 + 3 * ε0 / 2) := fun a ha =>
    ⟨ha.2.1, by linarith [ha.2.2, (abs_le.mp ha.1.1.2).2]⟩
  obtain ⟨D1, -, -⟩ := model_family_facts (S := S1) (L := -(2 * ε0)) (R := c0 + 3 * ε0)
    (a' := 0) (b' := c0 + ε0) (B := B) (by linarith) (by linarith) hB0
    (fun a => softWeberYExt F uc η Fstar a.1.1 a.1.2) (fun a => bulkP0Ext F a.1.1)
    (fun a => softQQ0 F uc η Fstar a.1.1 a.1.2) (fun a => softG0W F uc η Fstar a.1.1 a.1.2) (fun a => a.2)
    (fun a ha => hBY' a.1 ha.1) (fun a ha => hBP' a.1 ha.1)
    (fun a ha => hBQ' a.1 ha.1 a.2 ⟨by linarith [(hS1_U a ha).1], by linarith [(hS1_U a ha).2]⟩)
    (fun a ha => hBG' a.1 ha.1) hS1_U
  obtain ⟨-, D2, F2c⟩ := model_family_facts (S := S2) (L := -(2 * ε0)) (R := c0 + 3 * ε0)
    (a' := -(ε0 / 2)) (b' := c0 + 3 * ε0 / 2) (B := B) (by linarith) (by linarith) hB0
    (fun a => softWeberYExt F uc η Fstar a.1.1 a.1.2) (fun a => bulkP0Ext F a.1.1)
    (fun a => softQQ0 F uc η Fstar a.1.1 a.1.2) (fun a => softG0W F uc η Fstar a.1.1 a.1.2) (fun a => a.2)
    (fun a ha => hBY' a.1 ha.1) (fun a ha => hBP' a.1 ha.1)
    (fun a ha => hBQ' a.1 ha.1 a.2 ⟨by linarith [(hS2_U a ha).1], by linarith [(hS2_U a ha).2]⟩)
    (fun a ha => hBG' a.1 ha.1) hS2_U
  have hU1 : ∀ k : Fin 2, ∃ C δ : ℝ, 0 < δ ∧ ∀ a ∈ S1, ∀ h : ℝ, |h| < δ →
      |defectRow (fun s _ => bulkP0Ext F a.1.1 s) (fun u _ => softQQ0 F uc η Fstar a.1.1 a.1.2 u)
        (fun u _ => softG0W F uc η Fstar a.1.1 a.1.2 u) (fun _ _ => 0)
        (weberPiP (softWeberYExt F uc η Fstar a.1.1 a.1.2))
        (weberPiM (softWeberYExt F uc η Fstar a.1.1 a.1.2)) a.2 h k| ≤ C * |h| ^ 2 := fun k =>
    uniform_of_paf_pointwise (D1 k) fun a ha => by
      obtain ⟨C, δ, hδ, H⟩ := (hpt a.1 ha.1).1 k
      exact ⟨C, δ, hδ, fun h hh => H a.2 ha.2 h hh⟩
  have hU2 : ∃ C δ : ℝ, 0 < δ ∧ ∀ a ∈ S2, ∀ h : ℝ, |h| < δ →
      |Fcas (fun s _ => bulkP0Ext F a.1.1 s) (fun u _ => softG0W F uc η Fstar a.1.1 a.1.2 u) (fun _ _ => 0)
        (weberPiM (softWeberYExt F uc η Fstar a.1.1 a.1.2)) a.2 h - 1| ≤ C * |h| ^ 2 :=
    uniform_of_paf_pointwise (D2.sub (PAF.const 3 1)) fun a ha => by
      obtain ⟨C, δ, hδ, H⟩ := (hpt a.1 ha.1).2
      exact ⟨C, δ, hδ, fun h hh => H a.2 ha.2 h hh⟩
  obtain ⟨C0, d0, hd0, H0⟩ := hU1 0
  obtain ⟨C1', d1', hd1', H1⟩ := hU1 1
  obtain ⟨C2, d2, hd2, H2⟩ := hU2
  obtain ⟨Bp, dp, hdp, Hp⟩ := F2c
  set cg : ℝ := Real.sqrt (1 / (B1 + 1))
  refine ⟨ε0, B, Bp, cg, max C0 C1', C2, min (min d0 d1') (min d2 dp), hε0,
    lt_min (lt_min hd0 hd1') (lt_min hd2 hdp), Real.sqrt_pos.mpr (by positivity), hε0_r, ?_, ?_, ?_, ?_⟩
  · intro μ hμ hdist X hX u hu
    have hp : (μ, X) ∈ S0' := ⟨⟨hμ, hdist⟩, hX⟩
    have huJ : u ∈ J0 := ⟨hu.1, by
      have huc_le : uc μ - η / 2 ≤ c0 + ε0 := by dsimp only [c0]; linarith [(abs_le.mp hdist).2]
      linarith [hu.2]⟩
    have hVpos' : 0 < softV0 F uc η Fstar μ X u := lt_of_lt_of_le (by linarith) (hV_lb (μ, X) hp u huJ)
    have hVle : softV0 F uc η Fstar μ X u ≤ B1 :=
      (le_abs_self _).trans ((hbV (μ, X) (hS0'_sub hp)).bdd u (hJ0_sub huJ))
    refine ⟨Real.sqrt_le_sqrt (one_div_le_one_div_of_le hVpos' (by linarith)),
      (le_abs_self _).trans ((hBG' (μ, X) hp).bdd u huJ)⟩
  · intro μ hμ hdist X hX u hu h hh i j
    exact Hp ((μ, X), u) ⟨⟨⟨hμ, hdist⟩, hX⟩, hu⟩ h
      (lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_right _ _))) i j
  · intro μ hμ hdist X hX u hu h hh k
    fin_cases k
    · exact (H0 ((μ, X), u) ⟨⟨⟨hμ, hdist⟩, hX⟩, hu⟩ h
        (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _)))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (H1 ((μ, X), u) ⟨⟨⟨hμ, hdist⟩, hX⟩, hu⟩ h
        (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _)))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro μ hμ hdist X hX s hs h hh
    exact H2 ((μ, X), s) ⟨⟨⟨hμ, hdist⟩, hX⟩, hs⟩ h
      (lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_left _ _)))

/-- **Uniform Weber model bounds on the soft-edge interval `[0, uc μ - η / 2]`** over compact `K`
(`lem:cha-L`, `prop:cha-halfrow`, `thm:eng-corr`). -/
theorem softWeber_model_uniform {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hR : PrincipalReg F K 4)
    {η δ0 Fstar : ℝ} (hη : 0 < η) (hδ0 : 0 < δ0) (hFstar : 0 < Fstar)
    (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (huc_in : ∀ μ ∈ K, 0 < uc μ - η / 2 ∧ uc μ - η / 2 < F.L)
    (hgeom : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
      Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0 ∧ 0 < X - F.B 0 μ u) :
    ∃ εw Bg Bp cg C1 C2 δ : ℝ, 0 < εw ∧ 0 < δ ∧ 0 < cg ∧
      (∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 →
        ∀ u ∈ Icc (-(2 * εw)) (uc μ - η / 2 + 2 * εw),
          cg ≤ softG0W F uc η Fstar μ X u ∧ softG0W F uc η Fstar μ X u ≤ Bg) ∧
      (∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 →
        ∀ u ∈ Icc (-(εw / 2)) (uc μ - η / 2 + εw / 2), ∀ h : ℝ, |h| < δ → ∀ i j,
          |weberPiP (softWeberYExt F uc η Fstar μ X) u h i j| ≤ Bp ∧
          |weberPiM (softWeberYExt F uc η Fstar μ X) u h i j| ≤ Bp) ∧
      (∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 →
        ∀ u ∈ Icc 0 (uc μ - η / 2), ∀ h : ℝ, |h| < δ → ∀ k : Fin 2,
          |defectRow (fun s _ => bulkP0Ext F μ s) (fun u _ => softQQ0 F uc η Fstar μ X u)
            (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
            (weberPiP (softWeberYExt F uc η Fstar μ X)) (weberPiM (softWeberYExt F uc η Fstar μ X)) u h k| ≤
            C1 * |h| ^ 2) ∧
      (∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 →
        ∀ s ∈ Icc (-(εw / 2)) (uc μ - η / 2 + εw / 2), ∀ h : ℝ, |h| < δ →
          |Fcas (fun s _ => bulkP0Ext F μ s) (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
            (weberPiM (softWeberYExt F uc η Fstar μ X)) s h - 1| ≤ C2 * |h| ^ 2) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 1, 1, 1, 1, 1, 1, one_pos, one_pos, one_pos,
      fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  have hR2 : PrincipalReg F K 2 := principalReg_mono hR (by norm_num)
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hYt4⟩ :=
    softWeberY_c4_bound F hK hH hR hη hδ0 hFstar uc huc_spec huc_in hgeom
  obtain ⟨vlo, hvlo, hV_on⟩ := softV0_pos_on F hK hH hR hη hδ0 hFstar uc huc_spec huc_in hgeom
  -- Uniform bounds `0 < u2lo ≤ uc μ - η / 2 ≤ u2hi < F.L`
  obtain ⟨μlo, hμlo, hmin_u2⟩ := hK.exists_isMinOn hKne (huc_cont.sub continuousOn_const)
  obtain ⟨μhi, hμhi, hmax_u2⟩ := hK.exists_isMaxOn hKne (huc_cont.sub continuousOn_const)
  set u2lo : ℝ := uc μlo - η / 2
  set u2hi : ℝ := uc μhi - η / 2
  have hu2lo : 0 < u2lo := (huc_in μlo hμlo).1
  have hu2hi : u2hi < F.L := (huc_in μhi hμhi).2
  have hu2_bd : ∀ μ ∈ K, u2lo ≤ uc μ - η / 2 ∧ uc μ - η / 2 ≤ u2hi := fun μ hμ =>
    ⟨hmin_u2 hμ, hmax_u2 hμ⟩
  -- For each `μ0 ∈ K`, pick local constants
  have hloc : ∀ μ0 : K, ∃ ε0 Bg Bp cg C1 C2 δ : ℝ, 0 < ε0 ∧ 0 < δ ∧ 0 < cg ∧
      (∀ μ ∈ K, |uc μ - uc μ0.1| ≤ ε0 → ∀ X, |X - F.bandHi μ| ≤ δ0 →
        ∀ u ∈ Icc (-(2 * ε0)) (uc μ - η / 2 + 2 * ε0),
          cg ≤ softG0W F uc η Fstar μ X u ∧ softG0W F uc η Fstar μ X u ≤ Bg) ∧
      (∀ μ ∈ K, |uc μ - uc μ0.1| ≤ ε0 → ∀ X, |X - F.bandHi μ| ≤ δ0 →
        ∀ u ∈ Icc (-(ε0 / 2)) (uc μ - η / 2 + ε0 / 2), ∀ h : ℝ, |h| < δ → ∀ i j,
          |weberPiP (softWeberYExt F uc η Fstar μ X) u h i j| ≤ Bp ∧
          |weberPiM (softWeberYExt F uc η Fstar μ X) u h i j| ≤ Bp) ∧
      (∀ μ ∈ K, |uc μ - uc μ0.1| ≤ ε0 → ∀ X, |X - F.bandHi μ| ≤ δ0 →
        ∀ u ∈ Icc 0 (uc μ - η / 2), ∀ h : ℝ, |h| < δ → ∀ k : Fin 2,
          |defectRow (fun s _ => bulkP0Ext F μ s) (fun u _ => softQQ0 F uc η Fstar μ X u)
            (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
            (weberPiP (softWeberYExt F uc η Fstar μ X)) (weberPiM (softWeberYExt F uc η Fstar μ X)) u h k| ≤
            C1 * |h| ^ 2) ∧
      (∀ μ ∈ K, |uc μ - uc μ0.1| ≤ ε0 → ∀ X, |X - F.bandHi μ| ≤ δ0 →
        ∀ s ∈ Icc (-(ε0 / 2)) (uc μ - η / 2 + ε0 / 2), ∀ h : ℝ, |h| < δ →
          |Fcas (fun s _ => bulkP0Ext F μ s) (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
            (weberPiM (softWeberYExt F uc η Fstar μ X)) s h - 1| ≤ C2 * |h| ^ 2) := fun μ0 => by
    obtain ⟨ε0, Bg, Bp, cg, C1, C2, δ, hε0, hδ, hcg, -, h1, h2, h3, h4⟩ :=
      softWeber_model_uniform_local F hK hH hR hη hδ0 hFstar uc huc_spec huc_in hgeom
        hu2lo hu2hi hvlo hu2_bd hV_on hYt4 μ0.2
    exact ⟨ε0, Bg, Bp, cg, C1, C2, δ, hε0, hδ, hcg, h1, h2, h3, h4⟩
  choose ε0 Bg Bp cg C1 C2 δ hε0 hδ hcg hG hP hD hF using hloc
  -- Open cover of `K` by `{μ | |uc μ - uc μ0| < ε0 μ0}` (using `ContinuousOn` -> subspace open sets)
  have hopen : ∀ μ0 : K, ∃ U : Set Par, IsOpen U ∧ μ0.1 ∈ U ∧ ∀ μ ∈ U ∩ K, |uc μ - uc μ0.1| < ε0 μ0 := by
    intro μ0
    have hcont_at : ContinuousWithinAt (fun μ => |uc μ - uc μ0.1|) K μ0.1 :=
      (huc_cont.sub continuousOn_const).abs μ0.1 μ0.2
    have hmem : {μ | |uc μ - uc μ0.1| < ε0 μ0} ∈ 𝓝[K] μ0.1 :=
      hcont_at (isOpen_Iio.mem_nhds (by simpa using hε0 μ0))
    obtain ⟨U, hUo, hU0, hUsub⟩ := mem_nhdsWithin.mp hmem
    exact ⟨U, hUo, hU0, fun μ hμ => hUsub hμ⟩
  choose U hUo hU0 hUsub using hopen
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo (fun μ hμ => Set.mem_iUnion.mpr ⟨⟨μ, hμ⟩, hU0 ⟨μ, hμ⟩⟩)
  have ht_ne : t.Nonempty := by
    obtain ⟨μ, hμ⟩ := hKne
    obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (ht hμ)
    exact ⟨i, hi⟩
  set εw : ℝ := t.inf' ht_ne ε0
  set δg : ℝ := t.inf' ht_ne δ
  set cgg : ℝ := t.inf' ht_ne cg
  set Bgg : ℝ := t.sup' ht_ne Bg
  set Bpg : ℝ := t.sup' ht_ne Bp
  set C1g : ℝ := t.sup' ht_ne C1
  set C2g : ℝ := t.sup' ht_ne C2
  have hεw : 0 < εw := (Finset.lt_inf'_iff ht_ne).mpr fun i _ => hε0 i
  have hδg : 0 < δg := (Finset.lt_inf'_iff ht_ne).mpr fun i _ => hδ i
  have hcgg : 0 < cgg := (Finset.lt_inf'_iff ht_ne).mpr fun i _ => hcg i
  refine ⟨εw, Bgg, Bpg, cgg, C1g, C2g, δg, hεw, hδg, hcgg, ?_, ?_, ?_, ?_⟩
  · intro μ hμ X hX u hu
    obtain ⟨i, hi, hμi⟩ := Set.mem_iUnion₂.mp (ht hμ)
    have hdist : |uc μ - uc i.1| ≤ ε0 i := (hUsub i μ ⟨hμi, hμ⟩).le
    have hεle : εw ≤ ε0 i := Finset.inf'_le ε0 hi
    have h1 := hG i μ hμ hdist X hX u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨(Finset.inf'_le cg hi).trans h1.1, h1.2.trans (Finset.le_sup' Bg hi)⟩
  · intro μ hμ X hX u hu h hh i' j'
    obtain ⟨i, hi, hμi⟩ := Set.mem_iUnion₂.mp (ht hμ)
    have hdist : |uc μ - uc i.1| ≤ ε0 i := (hUsub i μ ⟨hμi, hμ⟩).le
    have hεle : εw ≤ ε0 i := Finset.inf'_le ε0 hi
    have hh' : |h| < δ i := lt_of_lt_of_le hh (Finset.inf'_le δ hi)
    have h1 := hP i μ hμ hdist X hX u ⟨by linarith [hu.1], by linarith [hu.2]⟩ h hh' i' j'
    exact ⟨h1.1.trans (Finset.le_sup' Bp hi), h1.2.trans (Finset.le_sup' Bp hi)⟩
  · intro μ hμ X hX u hu h hh k
    obtain ⟨i, hi, hμi⟩ := Set.mem_iUnion₂.mp (ht hμ)
    have hdist : |uc μ - uc i.1| ≤ ε0 i := (hUsub i μ ⟨hμi, hμ⟩).le
    have hh' : |h| < δ i := lt_of_lt_of_le hh (Finset.inf'_le δ hi)
    exact (hD i μ hμ hdist X hX u hu h hh' k).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' C1 hi) (by positivity))
  · intro μ hμ X hX s hs h hh
    obtain ⟨i, hi, hμi⟩ := Set.mem_iUnion₂.mp (ht hμ)
    have hdist : |uc μ - uc i.1| ≤ ε0 i := (hUsub i μ ⟨hμi, hμ⟩).le
    have hεle : εw ≤ ε0 i := Finset.inf'_le ε0 hi
    have hh' : |h| < δ i := lt_of_lt_of_le hh (Finset.inf'_le δ hi)
    exact (hF i μ hμ hdist X hX s ⟨by linarith [hs.1], by linarith [hs.2]⟩ h hh').trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' C2 hi) (by positivity))

/-! ### Section 4: Lattice comparison for the Weber chain on `[0, uc μ - η / 2]` -/

/-- **All five Weber defect fields for `chainW` (and patch 1 of `softChain`)** from
`softWeber_model_uniform` + `LatticeRem2 F K`. -/
theorem softWeber_lattice_defect {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hR : PrincipalReg F K 4)
    {η δ0 Fstar : ℝ} (hη : 0 < η) (hδ0 : 0 < δ0) (hFstar : 0 < Fstar)
    (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (huc_in : ∀ μ ∈ K, 0 < uc μ - η / 2 ∧ uc μ - η / 2 < F.L)
    (hgeom : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
      Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0 ∧ 0 < X - F.B 0 μ u)
    (hLR : LatticeRem2 F K) :
    ∃ (c_cas KD KA KB cgW BgW : ℝ) (N1 : ℕ), 0 < c_cas ∧ 0 ≤ KD ∧ 0 ≤ KA ∧ 0 ≤ KB ∧ 0 < cgW ∧ 0 ≤ BgW ∧
      (∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
        cgW ≤ softG0W F uc η Fstar μ X u ∧ softG0W F uc η Fstar μ X u ≤ BgW) ∧
      (∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ N ≥ N1,
        let h := F.step N
        let jmax := weberNR (uc μ - η / 2) h
        (∀ j ∈ Finset.Icc (0 : ℤ) jmax,
          c_cas ≤ |Fcas (weberPP F μ N) (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
            (weberPiM (softWeberYExt F uc η Fstar μ X)) (sNode h j) h|) ∧
        (∀ k ∈ Finset.Icc (0 : ℤ) (jmax - 1),
          |defectRow (weberPP F μ N) (weberQQ F μ N X) (fun u _ => softG0W F uc η Fstar μ X u)
            (fun _ _ => 0) (weberPiP (softWeberYExt F uc η Fstar μ X))
            (weberPiM (softWeberYExt F uc η Fstar μ X)) (uNode h k) h 0| ≤ KD * h ^ 2 ∧
          |defectRow (weberPP F μ N) (weberQQ F μ N X) (fun u _ => softG0W F uc η Fstar μ X u)
            (fun _ _ => 0) (weberPiP (softWeberYExt F uc η Fstar μ X))
            (weberPiM (softWeberYExt F uc η Fstar μ X)) (uNode h k) h 1| ≤ KD * h ^ 2) ∧
        (∀ k ∈ Finset.Icc (0 : ℤ) jmax,
          |softG0W F uc η Fstar μ X (uNode h k)| ≤ KA ∧ |(0 : ℝ)| ≤ KB)) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 0, 0, 0, 1, 1, 0, one_pos, le_rfl, le_rfl, le_rfl, one_pos, zero_le_one,
      fun _ h => h.elim, fun _ h => h.elim⟩
  have hR2 : PrincipalReg F K 2 := principalReg_mono hR (by norm_num)
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  obtain ⟨εw, Bg, Bp, cg, C1, C2, δ, hεw, hδ, hcg, hG, hP, hD, hF⟩ :=
    softWeber_model_uniform F hK hH hR hη hδ0 hFstar uc huc_spec huc_in hgeom
  obtain ⟨g, hHg⟩ := hH
  obtain ⟨CE, hCE⟩ := hLR
  obtain ⟨μhi, hμhi, hmax_u2⟩ := hK.exists_isMaxOn hKne (huc_cont.sub continuousOn_const)
  set u2hi : ℝ := uc μhi - η / 2
  have hu2hi : u2hi < F.L := (huc_in μhi hμhi).2
  set Thi : ℝ := (u2hi + F.L) / 2 with hThi_def
  have hThiL : Thi < F.L := by rw [hThi_def]; linarith
  have hgs : 0 < g := (hHg μhi hμhi).gstar_pos
  have hG_lb : ∀ μ ∈ K, ∀ s ∈ Icc 0 F.L, g ≤ F.G 0 μ s := fun μ hμ s hs => (hHg μ hμ).G0_lb s hs
  set CP : ℝ := F.L * |CE| / Real.sqrt ((F.L - Thi) * g)
  have hCP : 0 ≤ CP := div_nonneg (mul_nonneg F.L_pos.le (abs_nonneg _)) (Real.sqrt_nonneg _)
  have hBg0 : 0 ≤ Bg := by
    have h1 := hG μhi hμhi (F.bandHi μhi) (by simp [hδ0.le]) 0 ⟨by linarith, by linarith [(huc_in μhi hμhi).1]⟩
    linarith
  have hBp0 : 0 ≤ Bp := by
    have h1 := hP μhi hμhi (F.bandHi μhi) (by simp [hδ0.le]) 0 ⟨by linarith, by linarith [(huc_in μhi hμhi).1]⟩ 0
      (by simpa using hδ) 0 0
    exact (abs_nonneg _).trans h1.1
  set C1' : ℝ := max C1 0
  set C2' : ℝ := max C2 0
  set KD : ℝ := C1' + 2 * CP * Bg * Bp + |CE| * Bg
  set Ccas : ℝ := C2' + CP * Bg ^ 2 * Bp
  have hKD : 0 ≤ KD := by positivity
  have hCcas : 0 ≤ Ccas := by positivity
  -- Threshold `N1` so `h = F.step N < min δ (min (εw / 2) (min ((F.L - u2hi) / 4) (1 / √(2 * (Ccas + 1)))))`
  set δ1 : ℝ := min δ (min (εw / 2) (min ((F.L - u2hi) / 4) (1 / Real.sqrt (2 * (Ccas + 1)))))
  have hδ1 : 0 < δ1 := lt_min hδ (lt_min (by linarith) (lt_min (by linarith) (by positivity)))
  obtain ⟨N1, hN1⟩ := exists_nat_gt (F.L / δ1)
  refine ⟨1 / 2, KD, Bg, 0, cg, Bg, N1, by norm_num, hKD, hBg0, le_rfl, hcg, hBg0,
    fun μ hμ X hX u hu => hG μ hμ X hX u ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
  intro μ hμ X hX N hN
  set h := F.step N
  set jmax := weberNR (uc μ - η / 2) h
  have hh : 0 < h := FormalResearch.JB.stepSize_pos F.L_pos N
  have hh_lt : h < δ1 := by
    change F.L / ((N : ℝ) + 1) < δ1
    rw [div_lt_iff₀ (by positivity)]
    have hN' : F.L / δ1 < (N : ℝ) := lt_of_lt_of_le hN1 (Nat.cast_le.mpr hN)
    rw [div_lt_iff₀ hδ1] at hN'
    nlinarith
  have hh_δ : |h| < δ := by rw [abs_of_pos hh]; exact lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hh_ε : h < εw / 2 := lt_of_lt_of_le hh_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hh_L : h < (F.L - u2hi) / 4 :=
    lt_of_lt_of_le hh_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_cas : Ccas * h ^ 2 ≤ 1 / 2 := by
    have h1 : h < 1 / Real.sqrt (2 * (Ccas + 1)) :=
      lt_of_lt_of_le hh_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hsq : h ^ 2 ≤ 1 / (2 * (Ccas + 1)) := by
      have h2 := pow_le_pow_left₀ hh.le h1.le 2
      rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h2
    have h3 : (Ccas + 1) * h ^ 2 ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hsq; linarith
    nlinarith [sq_nonneg h]
  have hu2_le : uc μ - η / 2 ≤ u2hi := hmax_u2 hμ
  refine ⟨?_, ?_, ?_⟩
  · -- `cas_lbW`
    intro j hj
    have hj0 : (0 : ℤ) ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ jmax := (Finset.mem_Icc.mp hj).2
    have hs_ge : 0 ≤ sNode h j := by
      unfold sNode; have : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
      positivity
    have hsp_le : sNode h j + h / 2 ≤ uc μ - η / 2 + h := by
      have h1 : sNode h j + h / 2 = uNode h j + h := by unfold sNode uNode; ring
      rw [h1]
      have h2 := (SoftEdgeChart.uNode_mono_le hh.le hjm).trans (uNode_weberNR_le hh)
      linarith
    have hs_le : sNode h j ≤ Thi := by rw [hThi_def]; linarith
    have hs_in : sNode h j ∈ Icc (-(εw / 2)) (uc μ - η / 2 + εw / 2) :=
      ⟨by linarith, by linarith⟩
    have hsp_in : sNode h j + h / 2 ∈ Icc (-(εw / 2)) (uc μ - η / 2 + εw / 2) := ⟨by linarith, by linarith⟩
    have hsm_in : sNode h j - h / 2 ∈ Icc (-(2 * εw)) (uc μ - η / 2 + 2 * εw) :=
      ⟨by linarith, by linarith⟩
    have hmod := hF μ hμ X hX (sNode h j) hs_in h hh_δ
    have hpp_cl := weberPP_close F hG_lb hgs hThiL (fun μ hμ N s hs => (hCE μ hμ N s hs).1) hμ N ⟨hs_ge, hs_le⟩
    have hgp := hG μ hμ X hX (sNode h j + h / 2) ⟨by linarith [hsp_in.1], by linarith [hsp_in.2]⟩
    have hgm := hG μ hμ X hX (sNode h j - h / 2) hsm_in
    have hpm := (hP μ hμ X hX (sNode h j + h / 2) hsp_in h hh_δ 0 1).2
    have hdiff : |Fcas (weberPP F μ N) (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
        (weberPiM (softWeberYExt F uc η Fstar μ X)) (sNode h j) h -
        Fcas (fun s _ => bulkP0Ext F μ s) (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
          (weberPiM (softWeberYExt F uc η Fstar μ X)) (sNode h j) h| ≤ CP * Bg ^ 2 * Bp * h ^ 2 := by
      rw [Fcas_g_formula, Fcas_g_formula, ← sub_mul, abs_mul, abs_mul, abs_mul]
      have h1 : |softG0W F uc η Fstar μ X (sNode h j + h / 2)| ≤ Bg := by
        rw [abs_of_pos (lt_of_lt_of_le hcg hgp.1)]; exact hgp.2
      have h2 : |softG0W F uc η Fstar μ X (sNode h j - h / 2)| ≤ Bg := by
        rw [abs_of_pos (lt_of_lt_of_le hcg hgm.1)]; exact hgm.2
      calc |weberPP F μ N (sNode h j) h - bulkP0Ext F μ (sNode h j)| *
            (|softG0W F uc η Fstar μ X (sNode h j + h / 2)| *
              (|softG0W F uc η Fstar μ X (sNode h j - h / 2)| *
                |weberPiM (softWeberYExt F uc η Fstar μ X) (sNode h j + h / 2) h 0 1|))
          ≤ (CP * h ^ 2) * (Bg * (Bg * Bp)) :=
            mul_le_mul hpp_cl (mul_le_mul h1 (mul_le_mul h2 hpm (abs_nonneg _) hBg0)
              (by positivity) hBg0) (by positivity) (by positivity)
        _ = CP * Bg ^ 2 * Bp * h ^ 2 := by ring
    have htot : |Fcas (weberPP F μ N) (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
        (weberPiM (softWeberYExt F uc η Fstar μ X)) (sNode h j) h - 1| ≤ Ccas * h ^ 2 := by
      calc _ = |(Fcas (weberPP F μ N) (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
              (weberPiM (softWeberYExt F uc η Fstar μ X)) (sNode h j) h -
            Fcas (fun s _ => bulkP0Ext F μ s) (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
              (weberPiM (softWeberYExt F uc η Fstar μ X)) (sNode h j) h) +
            (Fcas (fun s _ => bulkP0Ext F μ s) (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
              (weberPiM (softWeberYExt F uc η Fstar μ X)) (sNode h j) h - 1)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ CP * Bg ^ 2 * Bp * h ^ 2 + C2 * |h| ^ 2 := add_le_add hdiff hmod
        _ ≤ CP * Bg ^ 2 * Bp * h ^ 2 + C2' * h ^ 2 := by
            rw [sq_abs]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        _ = Ccas * h ^ 2 := by ring
    have hle12 := htot.trans hh_cas
    have hge12 : 1 / 2 ≤ Fcas (weberPP F μ N) (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
        (weberPiM (softWeberYExt F uc η Fstar μ X)) (sNode h j) h := by linarith [(abs_le.mp hle12).1]
    exact hge12.trans (le_abs_self _)
  · -- `defect0W`, `defect1W`
    intro k hk
    have hk0 : (0 : ℤ) ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ jmax - 1 := (Finset.mem_Icc.mp hk).2
    have hu_in : uNode h k ∈ Icc 0 (uc μ - η / 2) :=
      uNode_mem_weberNR hh (by omega) (by omega)
    have hup_le : uNode h k + h / 2 ≤ Thi := by rw [hThi_def]; linarith [hu_in.2, hu2_le, hh_L]
    have hum_ge : 0 ≤ uNode h k - h / 2 := by
      unfold uNode
      have hk0' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      nlinarith
    have hup_in : uNode h k + h ∈ Icc (-(2 * εw)) (uc μ - η / 2 + 2 * εw) :=
      ⟨by linarith [hu_in.1], by linarith [hu_in.2, hh_ε]⟩
    have hum_in : uNode h k - h ∈ Icc (-(2 * εw)) (uc μ - η / 2 + 2 * εw) :=
      ⟨by linarith [hu_in.1, hh_ε], by linarith [hu_in.2]⟩
    have hpp_p := weberPP_close F hG_lb hgs hThiL (fun μ hμ N s hs => (hCE μ hμ N s hs).1) hμ N
      ⟨by linarith [hu_in.1], hup_le⟩
    have hpp_m := weberPP_close F hG_lb hgs hThiL (fun μ hμ N s hs => (hCE μ hμ N s hs).1) hμ N
      ⟨hum_ge, by rw [hThi_def]; linarith [hu_in.2, hu2_le]⟩
    have hqq_cl : |weberQQ F μ N X (uNode h k) h - softQQ0 F uc η Fstar μ X (uNode h k)| ≤ |CE| * h ^ 2 := by
      have hL_eq : softQQ0 F uc η Fstar μ X (uNode h k) = X - F.B 0 μ (uNode h k) := by
        obtain ⟨cF, _, _, hcF, _, _, hYforb, _, _, hYcd4, _⟩ :=
          softWeberY_c4_bound F hK ⟨g, hHg⟩ hR hη hδ0 hFstar uc huc_spec huc_in hgeom
        exact softWeberLanger_eq F ⟨g, hHg⟩ hR hFstar uc huc_in hgeom hμ hX
          (hYcd4 μ hμ X hX).1
          (fun v hv => ⟨by linarith [(hYforb μ hμ X hX v hv).1], (hYforb μ hμ X hX v hv).2.1⟩) hu_in
      rw [hL_eq]
      have h1 : weberQQ F μ N X (uNode h k) h = X - F.Bh μ h (uNode h k) := by unfold weberQQ; simp [h]
      rw [h1, show X - F.Bh μ h (uNode h k) - (X - F.B 0 μ (uNode h k)) =
        -(F.Bh μ h (uNode h k) - F.B 0 μ (uNode h k)) by ring, abs_neg]
      exact (hCE μ hμ N (uNode h k) ⟨hu_in.1, hu_in.2.trans (huc_in μ hμ).2.le⟩).2.trans
        (mul_le_mul_of_nonneg_right (le_abs_self CE) (sq_nonneg _))
    have hgp := hG μ hμ X hX (uNode h k + h) hup_in
    have hgm := hG μ hμ X hX (uNode h k - h) hum_in
    have hg0 := hG μ hμ X hX (uNode h k) ⟨by linarith [hu_in.1], by linarith [hu_in.2]⟩
    have hg_abs : ∀ u, cg ≤ softG0W F uc η Fstar μ X u → softG0W F uc η Fstar μ X u ≤ Bg →
        |softG0W F uc η Fstar μ X u| ≤ Bg := fun u h1 h2 => by
      rw [abs_of_pos (lt_of_lt_of_le hcg h1)]; exact h2
    have hstep : ∀ i : Fin 2,
        |defectRow (weberPP F μ N) (weberQQ F μ N X) (fun u _ => softG0W F uc η Fstar μ X u)
          (fun _ _ => 0) (weberPiP (softWeberYExt F uc η Fstar μ X))
          (weberPiM (softWeberYExt F uc η Fstar μ X)) (uNode h k) h i| ≤ KD * h ^ 2 := by
      intro i
      have hmod := hD μ hμ X hX (uNode h k) hu_in h hh_δ i
      have hPi := hP μ hμ X hX (uNode h k) ⟨by linarith [hu_in.1], by linarith [hu_in.2]⟩ h hh_δ 0 i
      have hdiff : |defectRow (weberPP F μ N) (weberQQ F μ N X) (fun u _ => softG0W F uc η Fstar μ X u)
            (fun _ _ => 0) (weberPiP (softWeberYExt F uc η Fstar μ X))
            (weberPiM (softWeberYExt F uc η Fstar μ X)) (uNode h k) h i -
          defectRow (fun s _ => bulkP0Ext F μ s) (fun u _ => softQQ0 F uc η Fstar μ X u)
            (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
            (weberPiP (softWeberYExt F uc η Fstar μ X))
            (weberPiM (softWeberYExt F uc η Fstar μ X)) (uNode h k) h i| ≤
          (2 * CP * Bg * Bp + |CE| * Bg) * h ^ 2 := by
        rw [defectRow_g_formula, defectRow_g_formula]
        have hdecomp :
            weberPP F μ N (uNode h k + h / 2) h * (softG0W F uc η Fstar μ X (uNode h k + h) *
              weberPiP (softWeberYExt F uc η Fstar μ X) (uNode h k) h 0 i) +
            weberPP F μ N (uNode h k - h / 2) h * (softG0W F uc η Fstar μ X (uNode h k - h) *
              weberPiM (softWeberYExt F uc η Fstar μ X) (uNode h k) h 0 i) -
            weberQQ F μ N X (uNode h k) h * (softG0W F uc η Fstar μ X (uNode h k) * (if i = 0 then 1 else 0)) -
            (bulkP0Ext F μ (uNode h k + h / 2) * (softG0W F uc η Fstar μ X (uNode h k + h) *
              weberPiP (softWeberYExt F uc η Fstar μ X) (uNode h k) h 0 i) +
            bulkP0Ext F μ (uNode h k - h / 2) * (softG0W F uc η Fstar μ X (uNode h k - h) *
              weberPiM (softWeberYExt F uc η Fstar μ X) (uNode h k) h 0 i) -
            softQQ0 F uc η Fstar μ X (uNode h k) * (softG0W F uc η Fstar μ X (uNode h k) * (if i = 0 then 1 else 0))) =
            (weberPP F μ N (uNode h k + h / 2) h - bulkP0Ext F μ (uNode h k + h / 2)) *
              (softG0W F uc η Fstar μ X (uNode h k + h) * weberPiP (softWeberYExt F uc η Fstar μ X) (uNode h k) h 0 i) +
            (weberPP F μ N (uNode h k - h / 2) h - bulkP0Ext F μ (uNode h k - h / 2)) *
              (softG0W F uc η Fstar μ X (uNode h k - h) * weberPiM (softWeberYExt F uc η Fstar μ X) (uNode h k) h 0 i) -
            (weberQQ F μ N X (uNode h k) h - softQQ0 F uc η Fstar μ X (uNode h k)) *
              (softG0W F uc η Fstar μ X (uNode h k) * (if i = 0 then 1 else 0)) := by ring
        rw [hdecomp]
        have hif : |(if i = 0 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have ht1 : |(weberPP F μ N (uNode h k + h / 2) h - bulkP0Ext F μ (uNode h k + h / 2)) *
            (softG0W F uc η Fstar μ X (uNode h k + h) * weberPiP (softWeberYExt F uc η Fstar μ X) (uNode h k) h 0 i)| ≤
            CP * h ^ 2 * (Bg * Bp) := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul hpp_p (mul_le_mul (hg_abs _ hgp.1 hgp.2) hPi.1 (abs_nonneg _) hBg0)
            (by positivity) (by positivity)
        have ht2 : |(weberPP F μ N (uNode h k - h / 2) h - bulkP0Ext F μ (uNode h k - h / 2)) *
            (softG0W F uc η Fstar μ X (uNode h k - h) * weberPiM (softWeberYExt F uc η Fstar μ X) (uNode h k) h 0 i)| ≤
            CP * h ^ 2 * (Bg * Bp) := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul hpp_m (mul_le_mul (hg_abs _ hgm.1 hgm.2) hPi.2 (abs_nonneg _) hBg0)
            (by positivity) (by positivity)
        have ht3 : |(weberQQ F μ N X (uNode h k) h - softQQ0 F uc η Fstar μ X (uNode h k)) *
            (softG0W F uc η Fstar μ X (uNode h k) * (if i = 0 then (1 : ℝ) else 0))| ≤
            |CE| * h ^ 2 * Bg := by
          rw [abs_mul, abs_mul]
          have : |softG0W F uc η Fstar μ X (uNode h k)| * |(if i = 0 then (1 : ℝ) else 0)| ≤ Bg * 1 :=
            mul_le_mul (hg_abs _ hg0.1 hg0.2) hif (abs_nonneg _) hBg0
          rw [mul_one] at this
          exact mul_le_mul hqq_cl this (by positivity) (by positivity)
        calc _ ≤ |(weberPP F μ N (uNode h k + h / 2) h - bulkP0Ext F μ (uNode h k + h / 2)) *
                (softG0W F uc η Fstar μ X (uNode h k + h) * weberPiP (softWeberYExt F uc η Fstar μ X) (uNode h k) h 0 i) +
              (weberPP F μ N (uNode h k - h / 2) h - bulkP0Ext F μ (uNode h k - h / 2)) *
                (softG0W F uc η Fstar μ X (uNode h k - h) * weberPiM (softWeberYExt F uc η Fstar μ X) (uNode h k) h 0 i)| +
              |(weberQQ F μ N X (uNode h k) h - softQQ0 F uc η Fstar μ X (uNode h k)) *
                (softG0W F uc η Fstar μ X (uNode h k) * (if i = 0 then (1 : ℝ) else 0))| := abs_sub _ _
          _ ≤ (CP * h ^ 2 * (Bg * Bp) + CP * h ^ 2 * (Bg * Bp)) + |CE| * h ^ 2 * Bg :=
              add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3
          _ = (2 * CP * Bg * Bp + |CE| * Bg) * h ^ 2 := by ring
      calc _ = |(defectRow (weberPP F μ N) (weberQQ F μ N X) (fun u _ => softG0W F uc η Fstar μ X u)
              (fun _ _ => 0) (weberPiP (softWeberYExt F uc η Fstar μ X))
              (weberPiM (softWeberYExt F uc η Fstar μ X)) (uNode h k) h i -
            defectRow (fun s _ => bulkP0Ext F μ s) (fun u _ => softQQ0 F uc η Fstar μ X u)
              (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
              (weberPiP (softWeberYExt F uc η Fstar μ X))
              (weberPiM (softWeberYExt F uc η Fstar μ X)) (uNode h k) h i) +
            defectRow (fun s _ => bulkP0Ext F μ s) (fun u _ => softQQ0 F uc η Fstar μ X u)
              (fun u _ => softG0W F uc η Fstar μ X u) (fun _ _ => 0)
              (weberPiP (softWeberYExt F uc η Fstar μ X))
              (weberPiM (softWeberYExt F uc η Fstar μ X)) (uNode h k) h i| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ (2 * CP * Bg * Bp + |CE| * Bg) * h ^ 2 + C1 * |h| ^ 2 := add_le_add hdiff hmod
        _ ≤ (2 * CP * Bg * Bp + |CE| * Bg) * h ^ 2 + C1' * h ^ 2 := by
            rw [sq_abs]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        _ = KD * h ^ 2 := by ring
    exact ⟨hstep 0, hstep 1⟩
  · -- `A_bdW`, `B_bdW`
    intro k hk
    have hu_in : uNode h k ∈ Icc 0 (uc μ - η / 2) :=
      uNode_mem_weberNR hh (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    have hg0 := hG μ hμ X hX (uNode h k) ⟨by linarith [hu_in.1], by linarith [hu_in.2]⟩
    refine ⟨?_, by simp⟩
    rw [abs_of_pos (lt_of_lt_of_le hcg hg0.1)]
    exact hg0.2

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.softWeber_model_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms softWeber_model_uniform

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.softWeber_lattice_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms softWeber_lattice_defect

end FormalResearch.JacobiEigenvectors.Charts
