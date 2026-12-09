module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordSoft
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkC4
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrector
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeChain

/-!
# Paper J, charts: soft-edge Weber coordinate `C^4` upgrade and Weber defect inputs

Source: Paper J `charts.tex` `prop:cha-halfrow`(b), `lem:cha-L`; `thmA.tex` `eq:tha-YLsoft`,
`prop:tha-W2` Step 1; `engine.tex` `thm:eng-corr`.

Upgrades the WP3a soft Weber coordinate `softWeberY` (`WeberCoordSoft.lean`, `C^3`) to `C^4` on
`[0, u_c - η/2]` under `PrincipalReg F K 4`, extends it symmetrically on both sides via `hestenes4Both`,
establishes the Langer identity and strict positivity of `V_0` on the forbidden collar, constructs the
leading corrector `softG0W = √(1 / V_0)`, and discharges all five defect fields (`cas_lbW`, `defect0W`,
`defect1W`, `A_bdW`, `B_bdW`) of `chainW` (and patch 1 of `softChain`) via the bulk P3/P4 machinery
(`model_family_facts`, `weber_K0_engine`, `uniform_of_paf_pointwise`, `latticeRem2_of_EK`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Finset Filter Topology Real intervalIntegral MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
open FormalResearch.JacobiEigenvectors.Engine

/-! ## Section 1: Two-sided `C^4` Hestenes reflection and `BSB` helper -/

/-- Two-sided `C^4` Hestenes reflection of `f` on `[0, T]` (`T > 0`) to `[-T/16, T + T/16]`:
equals `hestenes4 f u` for `u < 0`, `f u` on `[0, T]`, and `hestenes4 (fun t => f (T - t)) (T - u)`
for `u > T`. -/
def hestenes4Both (T : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u < 0 then hestenes4 f u else hestenes4 (fun t => f (T - t)) (T - u)

lemma hestenes4Both_eq_on {T : ℝ} {f : ℝ → ℝ} {u : ℝ} (hu : u ∈ Icc 0 T) :
    hestenes4Both T f u = f u := by
  unfold hestenes4Both
  rw [ite_eq_right (not_lt.mpr hu.1), hestenes4_of_nonneg _ (sub_nonneg.mpr hu.2), sub_sub_cancel]

lemma hestenes4Both_eq_left {T : ℝ} {f : ℝ → ℝ} {u : ℝ} (hu : u ≤ T) :
    hestenes4Both T f u = hestenes4 f u := by
  unfold hestenes4Both
  split_ifs with hlt
  · rfl
  · push Not at hlt
    rw [hestenes4_of_nonneg _ (sub_nonneg.mpr hu), sub_sub_cancel, hestenes4_of_nonneg _ hlt]

lemma hestenes4Both_eq_right {T : ℝ} {f : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) :
    hestenes4Both T f u = hestenes4 (fun t => f (T - t)) (T - u) := by
  unfold hestenes4Both
  rw [ite_eq_right (not_lt.mpr hu)]

/-- `iteratedDerivWithin k` of `t ↦ f (T - t)` on `Icc 0 T` has magnitude `|iteratedDerivWithin k f (Icc 0 T) (T - t)|`. -/
lemma iteratedDerivWithin_sub_left {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {N : ℕ}
    (hf : ContDiffOn ℝ (N : WithTop ℕ∞) f (Icc 0 T)) :
    ∀ k ≤ N, ∀ t ∈ Icc 0 T,
      iteratedDerivWithin k (fun s => f (T - s)) (Icc 0 T) t =
        (-1 : ℝ) ^ k * iteratedDerivWithin k f (Icc 0 T) (T - t) := by
  intro k hk
  induction k with
  | zero => intro t _; simp [iteratedDerivWithin_zero]
  | succ k ih =>
    intro t ht
    have hud : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
    have hfk : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Icc 0 T) := hf.of_le (by exact_mod_cast hk)
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k f (Icc 0 T)) (Icc 0 T) :=
      hfk.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self k) hud
    have ht' : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcomp : HasDerivWithinAt (fun s => (-1 : ℝ) ^ k * iteratedDerivWithin k f (Icc 0 T) (T - s))
        ((-1 : ℝ) ^ k * (derivWithin (iteratedDerivWithin k f (Icc 0 T)) (Icc 0 T) (T - t) * (-1)))
        (Icc 0 T) t := by
      have h1 : HasDerivWithinAt (fun s : ℝ => T - s) (-1) (Icc 0 T) t := by
        have h0 : HasDerivWithinAt (fun s : ℝ => T - s) (0 - 1) (Icc 0 T) t :=
          (hasDerivWithinAt_const t (Icc 0 T) T).sub (hasDerivWithinAt_id t (Icc 0 T))
        rwa [zero_sub] at h0
      have h2 := (hdiff (T - t) ht').hasDerivWithinAt.comp t h1 (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      exact h2.const_mul ((-1 : ℝ) ^ k)
    have hcongr : HasDerivWithinAt (iteratedDerivWithin k (fun s => f (T - s)) (Icc 0 T))
        ((-1 : ℝ) ^ k * (derivWithin (iteratedDerivWithin k f (Icc 0 T)) (Icc 0 T) (T - t) * (-1)))
        (Icc 0 T) t :=
      hcomp.congr (fun s hs => ih (by omega) s hs) (ih (by omega) t ht)
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, hcongr.derivWithin (hud t ht)]
    ring

/-- Two-sided `C^4` Hestenes extension: `ContDiffAt ℝ 4` on `Ioo (-(T/16)) (T + T/16)` and
`BSB (Icc a b) 4 (20 * 16 ^ 4 * M)` for any `[a, b] ⊆ Ioo (-(T/16)) (T + T/16)`. -/
lemma hestenes4Both_c4_bsb {T M a b : ℝ} (hT : 0 < T) (_hM0 : 0 ≤ M)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Icc 0 T))
    (hM : ∀ k ≤ 4, ∀ u ∈ Icc 0 T, |iteratedDerivWithin k f (Icc 0 T) u| ≤ M)
    (ha : -(T / 16) < a) (hb : b < T + T / 16) :
    (∀ u ∈ Icc a b, ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (hestenes4Both T f) u) ∧
    BSB (Icc a b) 4 (20 * 16 ^ 4 * M) (hestenes4Both T f) := by
  -- Left half: `hestenes4 f` on `Icc (-(T/16)) T`
  obtain ⟨hL_cd, _, hL_bd⟩ := hestenes4_c4_bound hT hf hM
  -- Right half: `hestenes4 g` where `g t = f (T - t)` on `Icc 0 T`
  let g : ℝ → ℝ := fun t => f (T - t)
  have hg_cd : ContDiffOn ℝ 4 g (Icc 0 T) :=
    hf.comp (contDiffOn_const.sub contDiffOn_id) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hg_M : ∀ k ≤ 4, ∀ t ∈ Icc 0 T, |iteratedDerivWithin k g (Icc 0 T) t| ≤ M := by
    intro k hk t ht
    rw [iteratedDerivWithin_sub_left hT hf k hk t ht, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hM k hk (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨hR_cd, _, hR_bd⟩ := hestenes4_c4_bound hT hg_cd hg_M
  -- `ContDiffAt ℝ 4` at every `u ∈ Icc a b`
  have hcdAt : ∀ u ∈ Icc a b, ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (hestenes4Both T f) u := by
    intro u hu
    rcases lt_or_ge u (3 * T / 4) with hlt | hge
    · have hmem : Icc (-(T / 16)) T ∈ 𝓝 u := Icc_mem_nhds (by linarith [hu.1]) (by linarith)
      have heq : hestenes4Both T f =ᶠ[𝓝 u] hestenes4 f :=
        Filter.eventually_of_mem hmem (fun v hv => hestenes4Both_eq_left hv.2)
      exact (hL_cd.contDiffAt hmem).congr_of_eventuallyEq heq
    · have hmem : Icc 0 (T + T / 16) ∈ 𝓝 u := Icc_mem_nhds (by linarith) (by linarith [hu.2])
      have heq : hestenes4Both T f =ᶠ[𝓝 u] fun v => hestenes4 g (T - v) :=
        Filter.eventually_of_mem hmem (fun v hv => hestenes4Both_eq_right hv.1)
      have hsub_mem : Icc (-(T / 16)) T ∈ 𝓝 (T - u) := Icc_mem_nhds (by linarith [hu.2]) (by linarith)
      have hcomp : ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (fun v => hestenes4 g (T - v)) u :=
        (hR_cd.contDiffAt hsub_mem).comp u (contDiffAt_const.sub contDiffAt_id)
      exact hcomp.congr_of_eventuallyEq heq
  refine ⟨hcdAt, fun n hn u hu => ?_, fun n hn u hu => ?_⟩
  · exact (exists_bsb_of_bsmoothOn (bsmoothOn_of_contDiffAt isCompact_Icc hcdAt)).choose_spec.2.1 n hn u hu
  · rw [← iteratedDeriv_eq_iterate]
    rcases lt_or_ge u (3 * T / 4) with hlt | hge
    · have hmem : Icc (-(T / 16)) T ∈ 𝓝 u := Icc_mem_nhds (by linarith [hu.1]) (by linarith)
      have heq : hestenes4Both T f =ᶠ[𝓝 u] hestenes4 f :=
        Filter.eventually_of_mem hmem (fun v hv => hestenes4Both_eq_left hv.2)
      rw [heq.iteratedDeriv_eq]
      have hI : iteratedDeriv n (hestenes4 f) u = iteratedDerivWithin n (hestenes4 f) (Icc (-(T / 16)) T) u :=
        (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith : -(T / 16) < T))
          ((hL_cd.contDiffAt hmem).of_le (by exact_mod_cast hn)) ⟨by linarith [hu.1], by linarith⟩).symm
      rw [hI]
      exact hL_bd n hn u ⟨by linarith [hu.1], by linarith⟩
    · have hmem : Icc 0 (T + T / 16) ∈ 𝓝 u := Icc_mem_nhds (by linarith) (by linarith [hu.2])
      have heq : hestenes4Both T f =ᶠ[𝓝 u] fun v => hestenes4 g (T - v) :=
        Filter.eventually_of_mem hmem (fun v hv => hestenes4Both_eq_right hv.1)
      rw [heq.iteratedDeriv_eq]
      have hsub_mem : Icc (-(T / 16)) T ∈ 𝓝 (T - u) := Icc_mem_nhds (by linarith [hu.2]) (by linarith)
      have hchain : iteratedDeriv n (fun v => hestenes4 g (T - v)) u =
          (-1 : ℝ) ^ n * iteratedDeriv n (hestenes4 g) (T - u) := by
        have h1 : ∀ k ≤ n, ∀ w, w ∈ Ioo 0 (T + T / 16) →
            iteratedDeriv k (fun v => hestenes4 g (T - v)) w =
              (-1 : ℝ) ^ k * iteratedDeriv k (hestenes4 g) (T - w) := by
          intro k hk
          induction k with
          | zero => intro w _; simp
          | succ k ih =>
            intro w hw
            have hwm : Ioo 0 (T + T / 16) ∈ 𝓝 w := isOpen_Ioo.mem_nhds hw
            have heqk : iteratedDeriv k (fun v => hestenes4 g (T - v)) =ᶠ[𝓝 w]
                fun v => (-1 : ℝ) ^ k * iteratedDeriv k (hestenes4 g) (T - v) :=
              Filter.eventually_of_mem hwm (fun v hv => ih (by omega) v hv)
            rw [iteratedDeriv_succ, heqk.deriv_eq]
            have hcdw : ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (hestenes4 g) (T - w) :=
              hR_cd.contDiffAt (Icc_mem_nhds (by linarith [hw.2]) (by linarith [hw.1]))
            have hd : HasDerivAt (iteratedDeriv k (hestenes4 g))
                (iteratedDeriv (k + 1) (hestenes4 g) (T - w)) (T - w) := by
              rw [iteratedDeriv_succ]
              have hdiff_k : DifferentiableAt ℝ (iteratedDeriv k (hestenes4 g)) (T - w) := by
                have hsm : BSmoothOn (Icc (T - w) (T - w)) 4 (hestenes4 g) :=
                  bsmoothOn_of_contDiffAt isCompact_Icc (fun x hx => by
                    have hx' : x = T - w := le_antisymm hx.2 hx.1
                    rwa [hx'])
                simpa [iteratedDeriv_eq_iterate] using
                  (exists_bsb_of_bsmoothOn hsm).choose_spec.2.1 k (by omega) (T - w) ⟨le_rfl, le_rfl⟩
              exact hdiff_k.hasDerivAt
            have hsubd : HasDerivAt (fun v : ℝ => T - v) (-1) w := by
              have h0 : HasDerivAt (fun v : ℝ => T - v) (0 - 1) w :=
                (hasDerivAt_const w T).sub (hasDerivAt_id w)
              rwa [zero_sub] at h0
            have hd' : HasDerivAt (fun v => (-1 : ℝ) ^ k * iteratedDeriv k (hestenes4 g) (T - v))
                ((-1 : ℝ) ^ k * (iteratedDeriv (k + 1) (hestenes4 g) (T - w) * (-1))) w :=
              (hd.comp w hsubd).const_mul _
            rw [hd'.deriv]
            ring
        exact h1 n le_rfl u ⟨by linarith, by linarith [hu.2]⟩
      rw [hchain, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hI : iteratedDeriv n (hestenes4 g) (T - u) =
          iteratedDerivWithin n (hestenes4 g) (Icc (-(T / 16)) T) (T - u) :=
        (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith : -(T / 16) < T))
          ((hR_cd.contDiffAt hsub_mem).of_le (by exact_mod_cast hn)) ⟨by linarith [hu.2], by linarith⟩).symm
      rw [hI]
      exact hR_bd n hn (T - u) ⟨by linarith [hu.2], by linarith⟩

/-! ## Section 2: `C^4` upgrade of `softWeberY` and soft Langer / `V_0` / `g_0` -/

/-- Extended soft Weber coordinate: two-sided `C^4` Hestenes extension of `softWeberY`. -/
def softWeberYExt {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (η Fstar : ℝ)
    (μ : Par) (X : ℝ) : ℝ → ℝ :=
  hestenes4Both (uc μ - η / 2) (softWeberY F uc η Fstar μ X)

/-- Soft Weber `V_0` on the extended coordinate: `V_0(u) = P_0(u) Π_-(u, 0)_{12}`. -/
def softV0 {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (η Fstar : ℝ)
    (μ : Par) (X u : ℝ) : ℝ :=
  V0fun (fun s _ => bulkP0Ext F μ s) (weberPiM (softWeberYExt F uc η Fstar μ X)) u

/-- Soft Weber leading corrector `g_0^W = √(1 / V_0)`. -/
def softG0W {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (η Fstar : ℝ)
    (μ : Par) (X u : ℝ) : ℝ :=
  Real.sqrt (1 / softV0 F uc η Fstar μ X u)

/-- Soft Weber Langer symbol `Q_0 = P_0 · weberLanger0`. -/
def softQQ0 {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (η Fstar : ℝ)
    (μ : Par) (X u : ℝ) : ℝ :=
  bulkP0Ext F μ u * weberLanger0 (softWeberYExt F uc η Fstar μ X u)
    (deriv (softWeberYExt F uc η Fstar μ X) u) u

lemma softWeberYExt_eq {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (η Fstar : ℝ)
    (μ : Par) (X : ℝ) {u : ℝ} (hu : u ∈ Icc 0 (uc μ - η / 2)) :
    softWeberYExt F uc η Fstar μ X u = softWeberY F uc η Fstar μ X u :=
  hestenes4Both_eq_on hu

/-- The ODE satisfied by `softWeberY` on `Icc 0 (uc μ - η / 2)`. -/
lemma softWeberY_hasDerivWithinAt {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hH : HypOn F K) (hR : PrincipalReg F K 3)
    {η δ0 Fstar : ℝ} (hFstar : 0 < Fstar) (uc : Par → ℝ)
    (huc_in : ∀ μ ∈ K, 0 < uc μ - η / 2 ∧ uc μ - η / 2 < F.L)
    (hgeom : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
      Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0 ∧ 0 < X - F.B 0 μ u)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : |X - F.bandHi μ| ≤ δ0)
    (hYc : ContinuousOn (softWeberY F uc η Fstar μ X) (Icc 0 (uc μ - η / 2)))
    {u : ℝ} (hu : u ∈ Icc 0 (uc μ - η / 2)) :
    HasDerivWithinAt (softWeberY F uc η Fstar μ X)
      (2 * (Real.log (softWeberY F uc η Fstar μ X u + Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u))
        - Real.log 2 - Real.log (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u +
          Real.sqrt (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u ^ 2 - u))) /
        Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u))
      (Icc 0 (uc μ - η / 2)) u := by
  obtain ⟨g, hHg⟩ := id hH
  set u2 := uc μ - η / 2
  have hu2in : 0 < u2 ∧ u2 < F.L := huc_in μ hμ
  have hGpos : ∀ v ∈ Icc 0 F.L, 0 < F.G 0 μ v := fun v hv =>
    lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb v hv)
  have hGc : ContinuousOn (F.G 0 μ) (Icc 0 u2) := (hR.1.1 μ hμ).continuousOn.mono (Icc_subset_Icc le_rfl hu2in.2.le)
  have hBc : ContinuousOn (F.B 0 μ) (Icc 0 u2) := (hR.2.1 μ hμ).continuousOn.mono (Icc_subset_Icc le_rfl hu2in.2.le)
  have hAge : ∀ v ∈ Icc 0 u2, Fstar ≤ softA F.L (F.G 0 μ) (F.B 0 μ) Fstar u2 X v := fun v hv =>
    softA_ge_Fstar hv.1 hv.2 hu2in.2 hGc hBc (fun w hw => hGpos w ⟨hw.1, hw.2.trans hu2in.2.le⟩) (hgeom μ hμ X hX)
  have hYspec : ∀ v ∈ Icc 0 u2,
      2 * Real.sqrt v < softWeberY F uc η Fstar μ X v ∧
      Ftilde v (softWeberY F uc η Fstar μ X v) = softAtilde F.L (F.G 0 μ) (F.B 0 μ) Fstar u2 X v := by
    intro v hv
    obtain ⟨h1, h2⟩ := softWeberY_spec F uc η Fstar hv.1 (lt_of_lt_of_le hFstar (hAge v hv))
    refine ⟨h1, ?_⟩
    unfold Fmod softA at h2
    linarith
  have hYu := (hYspec u hu).1
  have hYpos : 0 < softWeberY F uc η Fstar μ X u := lt_of_le_of_lt (by positivity) hYu
  have h4u : 4 * u < softWeberY F uc η Fstar μ X u ^ 2 := by
    have h1 : (2 * Real.sqrt u) ^ 2 < softWeberY F uc η Fstar μ X u ^ 2 :=
      pow_lt_pow_left₀ hYu (by positivity) (by norm_num)
    rw [mul_pow, Real.sq_sqrt hu.1] at h1; linarith
  -- Derivative of `softAtilde` on `Icc 0 u2`
  let gInt : ℝ → ℝ := fun v => Real.log (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X v +
    Real.sqrt (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X v ^ 2 - v))
  have hgInt_c : ContinuousOn gInt (Icc 0 u2) := by
    have ha_c : ContinuousOn (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X) (Icc 0 u2) := by
      unfold softPhysA
      refine (continuousOn_const.sub hBc).div (continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).mul hGc).sqrt)) ?_
      intro v hv
      have hLG : 0 < (F.L - v) * F.G 0 μ v := mul_pos (by linarith [hv.2, hu2in.2]) (hGpos v ⟨hv.1, hv.2.trans hu2in.2.le⟩)
      exact (by positivity : 0 < 2 * Real.sqrt ((F.L - v) * F.G 0 μ v)).ne'
    refine (ha_c.add ((ha_c.pow 2).sub continuousOn_id).sqrt).log ?_
    intro v hv
    have h1 := (softPhysA_pos_and_sq_gt (lt_of_le_of_lt hv.2 hu2in.2) (hGpos v ⟨hv.1, hv.2.trans hu2in.2.le⟩)
      (hgeom μ hμ X hX v hv).1 (hgeom μ hμ X hX v hv).2).1
    exact (by positivity : 0 < softPhysA F.L (F.G 0 μ) (F.B 0 μ) X v +
      Real.sqrt (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X v ^ 2 - v)).ne'
  have hAtilde_d : HasDerivWithinAt (softAtilde F.L (F.G 0 μ) (F.B 0 μ) Fstar u2 X)
      (-gInt u - 1 / 2) (Icc 0 u2) u := by
    let gExt : ℝ → ℝ := fun v => gInt (max 0 (min v u2))
    have hgExt_c : Continuous gExt :=
      hgInt_c.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
        (fun v => ⟨le_max_left _ _, max_le hu2in.1.le (min_le_right _ _)⟩)
    have hgExt_eq : ∀ v ∈ Icc 0 u2, gExt v = gInt v := fun v hv => by
      simp only [gExt, min_eq_left hv.2, max_eq_right hv.1]
    have hint_d : HasDerivWithinAt (fun v => ∫ s in v..u2, gInt s) (-gInt u) (Icc 0 u2) u := by
      have h1 : HasDerivAt (fun v => ∫ s in u2..v, gExt s) (gExt u) u :=
        intervalIntegral.integral_hasDerivAt_right (hgExt_c.intervalIntegrable u2 u)
          (hgExt_c.stronglyMeasurableAtFilter _ _) hgExt_c.continuousAt
      have h2 : HasDerivWithinAt (fun v => -(∫ s in u2..v, gExt s)) (-gInt u) (Icc 0 u2) u := by
        rw [← hgExt_eq u hu]
        exact h1.neg.hasDerivWithinAt
      refine h2.congr (fun v hv => ?_) ?_
      · rw [← intervalIntegral.integral_symm u2 v]
        refine intervalIntegral.integral_congr (fun s hs => ?_)
        rw [Set.uIcc_of_le hv.2] at hs
        exact (hgExt_eq s ⟨hv.1.trans hs.1, hs.2⟩).symm
      · rw [← intervalIntegral.integral_symm u2 u]
        refine intervalIntegral.integral_congr (fun s hs => ?_)
        rw [Set.uIcc_of_le hu.2] at hs
        exact (hgExt_eq s ⟨hu.1.trans hs.1, hs.2⟩).symm
    have h3 : HasDerivWithinAt
        (fun v => (Fstar - (1 / 2 : ℝ) * (u2 * Real.log u2 - u2)) - (1 / 2 : ℝ) * v + ∫ s in v..u2, gInt s)
        (0 - (1 / 2 : ℝ) * 1 + -gInt u) (Icc 0 u2) u :=
      (((hasDerivWithinAt_const u (Icc 0 u2) (Fstar - (1 / 2 : ℝ) * (u2 * Real.log u2 - u2))).sub
        ((hasDerivWithinAt_id u (Icc 0 u2)).const_mul (1 / 2 : ℝ))).add hint_d)
    refine (h3.congr (fun v _ => by unfold softAtilde; dsimp [gInt])
      (by unfold softAtilde; dsimp [gInt])).congr_deriv (by ring)
  have hFz := hasDerivAt_Ftilde_z hYpos h4u
  have hFu := hasDerivAt_Ftilde_u hYpos h4u
  have hF2_ne : (1 / 2 : ℝ) * Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u) ≠ 0 := by
    have : 0 < softWeberY F uc η Fstar μ X u ^ 2 - 4 * u := by linarith
    positivity
  have hF_diff : HasFDerivAt (fun p : ℝ × ℝ => Ftilde p.1 p.2)
      ((-(Real.log (softWeberY F uc η Fstar μ X u + Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u))
          - Real.log 2 + 1 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (((1 / 2 : ℝ) * Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u)) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (u, softWeberY F uc η Fstar μ X u) := by
    have hFcd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Ftilde p.1 p.2) (u, softWeberY F uc η Fstar μ X u) := by
      unfold Ftilde
      have hsq : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.sqrt (p.2 ^ 2 - 4 * p.1)) (u, softWeberY F uc η Fstar μ X u) :=
        ((contDiffAt_snd.pow 2).sub (contDiffAt_const.mul contDiffAt_fst)).sqrt (by linarith)
      have hlog : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.log (p.2 + Real.sqrt (p.2 ^ 2 - 4 * p.1)))
          (u, softWeberY F uc η Fstar μ X u) :=
        (contDiffAt_snd.add hsq).log (by positivity)
      exact (((contDiffAt_snd.div_const 4).mul hsq).sub (contDiffAt_fst.mul hlog)).add
        (contDiffAt_fst.mul contDiffAt_const)
    obtain ⟨L, hL⟩ := hFcd.differentiableAt one_ne_zero
    have hL1 : L (1, 0) = -(Real.log (softWeberY F uc η Fstar μ X u +
        Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u)) - Real.log 2 + 1 / 2) := by
      have hp : HasDerivAt (fun t : ℝ => (t, softWeberY F uc η Fstar μ X u)) (1, 0) u :=
        (hasDerivAt_id u).prodMk (hasDerivAt_const u (softWeberY F uc η Fstar μ X u))
      have hc := hL.comp_hasDerivAt u hp
      have heq := hc.unique hFu
      rw [Real.log_div (by positivity) (by norm_num)] at heq
      linarith
    have hL2 : L (0, 1) = (1 / 2 : ℝ) * Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u) := by
      have hp : HasDerivAt (fun t : ℝ => (u, t)) (0, 1) (softWeberY F uc η Fstar μ X u) :=
        (hasDerivAt_const (softWeberY F uc η Fstar μ X u) u).prodMk (hasDerivAt_id _)
      have hc := hL.comp_hasDerivAt (softWeberY F uc η Fstar μ X u) hp
      exact hc.unique hFz
    have hLeq : L = (-(Real.log (softWeberY F uc η Fstar μ X u +
          Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u)) - Real.log 2 + 1 / 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (((1 / 2 : ℝ) * Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      apply ContinuousLinearMap.ext
      rintro ⟨a, b⟩
      have hdecomp : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul, hL1, hL2]
      simp [smul_eq_mul]
      ring
    rwa [← hLeq]
  have himp := hasDerivWithinAt_of_implicit
    (F := fun p : ℝ × ℝ => Ftilde p.1 p.2)
    (y := softWeberY F uc η Fstar μ X)
    (A := softAtilde F.L (F.G 0 μ) (F.B 0 μ) Fstar u2 X)
    (s := Icc 0 u2) (u := u)
    (F1 := -(Real.log (softWeberY F uc η Fstar μ X u + Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u))
      - Real.log 2 + 1 / 2))
    (F2 := (1 / 2 : ℝ) * Real.sqrt (softWeberY F uc η Fstar μ X u ^ 2 - 4 * u))
    (A' := -gInt u - 1 / 2)
    hu (fun v hv => (hYspec v hv).2) (hYc u hu) hF_diff hF2_ne hAtilde_d
  refine himp.congr_deriv ?_
  dsimp only [gInt]
  field_simp [hF2_ne]
  ring

/-- **Upgrade of `softWeberY` to `C^4` on `Icc 0 (uc μ - η / 2)` with uniform `C^4` bound**
under `PrincipalReg F K 4`, by rescaling to `Icc 0 1` and applying `JetFam.of_deriv` four times. -/
theorem softWeberY_c4_bound {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hR : PrincipalReg F K 4)
    {η δ0 Fstar : ℝ} (hη : 0 < η) (hδ0 : 0 < δ0) (hFstar : 0 < Fstar)
    (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (huc_in : ∀ μ ∈ K, 0 < uc μ - η / 2 ∧ uc μ - η / 2 < F.L)
    (hgeom : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
      Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0 ∧ 0 < X - F.B 0 μ u) :
    ∃ (cF CY M4 : ℝ), 0 < cF ∧ 0 ≤ CY ∧ 0 ≤ M4 ∧
      (∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
        4 * u + cF ≤ softWeberY F uc η Fstar μ X u ^ 2 ∧ 0 < softWeberY F uc η Fstar μ X u ∧
        softWeberY F uc η Fstar μ X u ≤ CY) ∧
      (∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
        (∫ v in u..(softWeberY F uc η Fstar μ X u ^ 2 / 4),
          arccoshR (softWeberY F uc η Fstar μ X u / (2 * Real.sqrt v))) =
          Fstar + ∫ v in u..(uc μ - η / 2),
            arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) ∧
      ContinuousOn (fun p : Par × ℝ × ℝ => softWeberY F uc η Fstar p.1 p.2.1 p.2.2) (softDomain F K uc η δ0) ∧
      (∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 →
        ContDiffOn ℝ 4 (softWeberY F uc η Fstar μ X) (Icc 0 (uc μ - η / 2)) ∧
        ∀ k ≤ 4, ∀ u ∈ Icc 0 (uc μ - η / 2),
          |iteratedDerivWithin k (softWeberY F uc η Fstar μ X) (Icc 0 (uc μ - η / 2)) u| ≤ M4) ∧
      JetFam {p : Par × ℝ | p.1 ∈ K ∧ |p.2 - F.bandHi p.1| ≤ δ0} (Icc 0 1) 4
        (fun p t => softWeberY F uc η Fstar p.1 p.2 (t * (uc p.1 - η / 2))) := by
  have hR3 : PrincipalReg F K 3 := principalReg_mono hR (by norm_num : 3 ≤ 4)
  have hR2 : PrincipalReg F K 2 := principalReg_mono hR (by norm_num : 2 ≤ 4)
  obtain ⟨Y, cF, CY, C3, hcF, hCY, _, hYforb, hYle, hmatch, hYcont, hYcd3⟩ :=
    exists_soft_weber_coord F hK hH hR3 hη hδ0 hFstar uc huc_spec huc_in hgeom
  -- Note `Y = softWeberY F uc η Fstar` on `softDomain` by uniqueness of `Fmod`!
  have hYeq : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
      Y μ X u = softWeberY F uc η Fstar μ X u := by
    intro μ hμ X hX u hu
    obtain ⟨g, hHg⟩ := hH
    have hu2in := huc_in μ hμ
    have hGc : ContinuousOn (F.G 0 μ) (Icc 0 (uc μ - η / 2)) :=
      (hR3.1.1 μ hμ).continuousOn.mono (Icc_subset_Icc le_rfl hu2in.2.le)
    have hBc : ContinuousOn (F.B 0 μ) (Icc 0 (uc μ - η / 2)) :=
      (hR3.2.1 μ hμ).continuousOn.mono (Icc_subset_Icc le_rfl hu2in.2.le)
    have hGpos : ∀ v ∈ Icc 0 (uc μ - η / 2), 0 < F.G 0 μ v := fun v hv =>
      lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb v ⟨hv.1, hv.2.trans hu2in.2.le⟩)
    have hAge : Fstar ≤ softA F.L (F.G 0 μ) (F.B 0 μ) Fstar (uc μ - η / 2) X u :=
      softA_ge_Fstar hu.1 hu.2 hu2in.2 hGc hBc hGpos (hgeom μ hμ X hX)
    obtain ⟨hS1, hS2⟩ := softWeberY_spec F uc η Fstar hu.1 (lt_of_lt_of_le hFstar hAge)
    have hAeq : softA F.L (F.G 0 μ) (F.B 0 μ) Fstar (uc μ - η / 2) X u =
        Fstar + ∫ v in u..(uc μ - η / 2), arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) :=
      softA_eq_integral hu.1 hu.2 hu2in.2 hGc hBc hGpos (hgeom μ hμ X hX)
    have hF1 : Fmod u (Y μ X u) = softA F.L (F.G 0 μ) (F.B 0 μ) Fstar (uc μ - η / 2) X u := by
      rw [hAeq, ← hmatch μ hμ X hX u hu,
        integral_arccoshR_eq_Fmod hu.1 (hYforb μ hμ X hX u hu).2 (by linarith [(hYforb μ hμ X hX u hu).1])]
    have hYgt : 2 * Real.sqrt u ≤ Y μ X u := by
      have h4 := (hYforb μ hμ X hX u hu).1
      have hYp := (hYforb μ hμ X hX u hu).2
      have hsq : (2 * Real.sqrt u) ^ 2 ≤ Y μ X u ^ 2 := by rw [mul_pow, Real.sq_sqrt hu.1]; linarith
      nlinarith only [hsq, hYp, Real.sqrt_nonneg u]
    exact (Fmod_strictMonoOn hu.1).injOn hYgt hS1.le (hF1.trans hS2.symm)
  have hYcont' : ContinuousOn (fun p : Par × ℝ × ℝ => softWeberY F uc η Fstar p.1 p.2.1 p.2.2) (softDomain F K uc η δ0) :=
    hYcont.congr fun p hp => (hYeq p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).symm
  -- Compact parameter set `S = {(μ, X) | μ ∈ K ∧ |X - bandHi μ| ≤ δ0}`
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  have hhi_cont : ContinuousOn F.bandHi K := continuousOn_bandHi_of_uc F hR2 uc huc_cont huc_spec
  let S : Set (Par × ℝ) := {p | p.1 ∈ K ∧ |p.2 - F.bandHi p.1| ≤ δ0}
  have hSc : IsCompact S := by
    have hDom := isCompact_softDomain F hK uc η δ0 huc_cont hhi_cont huc_in
    have himg : (fun q : Par × ℝ × ℝ => (q.1, q.2.1)) '' (softDomain F K uc η δ0) = S := by
      ext ⟨μ, X⟩
      simp only [Set.mem_image, softDomain, S, Set.mem_ofPred_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨μ', X', u'⟩, ⟨hμ', hX', _⟩, rfl, rfl⟩; exact ⟨hμ', hX'⟩
      · rintro ⟨hμ, hX⟩; exact ⟨(μ, X, 0), ⟨hμ, hX, le_rfl, (huc_in μ hμ).1.le⟩, rfl, rfl⟩
    rw [← himg]
    exact hDom.image (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  -- Rescaled coordinate `Ỹ(p, t) = softWeberY p.1 p.2 (t * (uc p.1 - η / 2))` on `J = Icc 0 1`
  let J : Set ℝ := Icc 0 1
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc one_pos
  let T : Par × ℝ → ℝ := fun p => uc p.1 - η / 2
  have hTc : ContinuousOn T S :=
    (huc_cont.comp continuous_fst.continuousOn (fun p (hp : p ∈ S) => hp.1)).sub continuousOn_const
  let U : Par × ℝ → ℝ → ℝ := fun p t => t * T p
  have hUJ : JetFam S J 4 U := JetFam.mul hJ 4 (JetFam.id hJ 4) (JetFam.const hJ hTc 4)
  let Yt : Par × ℝ → ℝ → ℝ := fun p t => softWeberY F uc η Fstar p.1 p.2 (U p t)
  have hYt_cont : ContinuousOn (fun w : (Par × ℝ) × ℝ => Yt w.1 w.2) (S ×ˢ J) := by
    have hmap : ContinuousOn (fun w : (Par × ℝ) × ℝ => (w.1.1, w.1.2, U w.1 w.2)) (S ×ˢ J) :=
      (continuous_fst.comp continuous_fst).continuousOn.prodMk
        ((continuous_snd.comp continuous_fst).continuousOn.prodMk
          (continuous_snd.continuousOn.mul (hTc.comp continuous_fst.continuousOn (fun w hw => hw.1))))
    exact hYcont'.comp hmap fun w hw => ⟨hw.1.1, hw.1.2, mul_nonneg hw.2.1 (huc_in w.1.1 hw.1.1).1.le,
      mul_le_of_le_one_left (huc_in w.1.1 hw.1.1).1.le hw.2.2⟩
  -- `G0(U)` and `B0(U)` are `JetFam S J 4`
  have hG0_J : JetFam S J 4 (fun p t => F.G 0 p.1 (U p t)) := by
    have h1 : JetFam (K) (Icc 0 F.L) 4 (F.G 0) := ⟨hR.1.1, hR.1.2⟩
    have h1' : JetFam S (Icc 0 F.L) 4 (fun p => F.G 0 p.1) :=
      ⟨fun p hp => h1.1 p.1 hp.1, fun j hj => (h1.2 j hj).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn (fun w hw => ⟨hw.1.1, hw.2⟩)⟩
    -- Composition of `JetFam` with `U`: prove via `JointC` / `JetFam` chain rule
    -- Wait: `JointC.comp` in `PCCoordAnalytic` or direct `JetFam` composition!
    -- Even simpler: `F.G 0 p.1 (t * T p)` has `iteratedDerivWithin j` = `T p ^ j * iteratedDerivWithin j (F.G 0 p.1) (Icc 0 F.L) (t * T p)`!
    refine ⟨fun p hp => (hR.1.1 p.1 hp.1).comp (hUJ.1 p hp) (fun t ht =>
      ⟨mul_nonneg ht.1 (huc_in p.1 hp.1).1.le,
       (mul_le_of_le_one_left (huc_in p.1 hp.1).1.le ht.2).trans (huc_in p.1 hp.1).2.le⟩), fun j hj => ?_⟩
    have hscale : ∀ (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (hcL : c ≤ F.L),
        ContDiffOn ℝ 4 f (Icc 0 F.L) → ∀ k ≤ 4, ∀ t ∈ J,
          iteratedDerivWithin k (fun s => f (s * c)) J t = c ^ k * iteratedDerivWithin k f (Icc 0 F.L) (t * c) := by
      intro f c hc hcL hf k hk
      induction k with
      | zero => intro t _; simp [iteratedDerivWithin_zero]
      | succ k ih =>
        intro t ht
        have hud := uniqueDiffOn_Icc F.L_pos
        have hfk : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Icc 0 F.L) := hf.of_le (by exact_mod_cast hk)
        have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k f (Icc 0 F.L)) (Icc 0 F.L) :=
          hfk.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self k) hud
        have htc : t * c ∈ Icc 0 F.L := ⟨mul_nonneg ht.1 hc.le, (mul_le_of_le_one_left hc.le ht.2).trans hcL⟩
        have h1 : HasDerivWithinAt (fun s => c ^ k * iteratedDerivWithin k f (Icc 0 F.L) (s * c))
            (c ^ k * (derivWithin (iteratedDerivWithin k f (Icc 0 F.L)) (Icc 0 F.L) (t * c) * c)) J t := by
          have hm : HasDerivWithinAt (fun s : ℝ => s * c) c J t := by
            simpa using (hasDerivWithinAt_id t J).mul_const c
          exact ((hdiff (t * c) htc).hasDerivWithinAt.comp t hm
            (show Set.MapsTo (fun s => s * c) J (Icc 0 F.L) from fun s hs =>
              ⟨mul_nonneg hs.1 hc.le, (mul_le_of_le_one_left hc.le hs.2).trans hcL⟩)).const_mul (c ^ k)
        have h2 := h1.congr (fun s hs => ih (by omega) s hs) (ih (by omega) t ht)
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, h2.derivWithin (hJ t ht)]
        ring
    have hTc_fst : ContinuousOn (fun w : (Par × ℝ) × ℝ => T w.1) (S ×ˢ J) :=
      hTc.comp continuous_fst.continuousOn (fun w (hw : w ∈ S ×ˢ J) => hw.1)
    have hcont : ContinuousOn (fun w : (Par × ℝ) × ℝ =>
        T w.1 ^ j * iteratedDerivWithin j (F.G 0 w.1.1) (Icc 0 F.L) (U w.1 w.2)) (S ×ˢ J) :=
      (hTc_fst.pow j).mul
        ((hR.1.2 j hj).comp
          ((continuous_fst.comp continuous_fst).continuousOn.prodMk (continuous_snd.continuousOn.mul hTc_fst))
          (fun w (hw : w ∈ S ×ˢ J) => ⟨hw.1.1, mul_nonneg hw.2.1 (huc_in w.1.1 hw.1.1).1.le,
            (mul_le_of_le_one_left (huc_in w.1.1 hw.1.1).1.le hw.2.2).trans (huc_in w.1.1 hw.1.1).2.le⟩))
    exact hcont.congr fun w hw => hscale (F.G 0 w.1.1) (T w.1) (huc_in w.1.1 hw.1.1).1
      (huc_in w.1.1 hw.1.1).2.le (hR.1.1 w.1.1 hw.1.1) j hj w.2 hw.2
  have hB0_J : JetFam S J 4 (fun p t => F.B 0 p.1 (U p t)) := by
    refine ⟨fun p hp => (hR.2.1 p.1 hp.1).comp (hUJ.1 p hp) (fun t ht =>
      ⟨mul_nonneg ht.1 (huc_in p.1 hp.1).1.le,
       (mul_le_of_le_one_left (huc_in p.1 hp.1).1.le ht.2).trans (huc_in p.1 hp.1).2.le⟩), fun j hj => ?_⟩
    have hscale : ∀ (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (hcL : c ≤ F.L),
        ContDiffOn ℝ 4 f (Icc 0 F.L) → ∀ k ≤ 4, ∀ t ∈ J,
          iteratedDerivWithin k (fun s => f (s * c)) J t = c ^ k * iteratedDerivWithin k f (Icc 0 F.L) (t * c) := by
      intro f c hc hcL hf k hk
      induction k with
      | zero => intro t _; simp [iteratedDerivWithin_zero]
      | succ k ih =>
        intro t ht
        have hud := uniqueDiffOn_Icc F.L_pos
        have hfk : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Icc 0 F.L) := hf.of_le (by exact_mod_cast hk)
        have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k f (Icc 0 F.L)) (Icc 0 F.L) :=
          hfk.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self k) hud
        have htc : t * c ∈ Icc 0 F.L := ⟨mul_nonneg ht.1 hc.le, (mul_le_of_le_one_left hc.le ht.2).trans hcL⟩
        have h1 : HasDerivWithinAt (fun s => c ^ k * iteratedDerivWithin k f (Icc 0 F.L) (s * c))
            (c ^ k * (derivWithin (iteratedDerivWithin k f (Icc 0 F.L)) (Icc 0 F.L) (t * c) * c)) J t := by
          have hm : HasDerivWithinAt (fun s : ℝ => s * c) c J t := by
            simpa using (hasDerivWithinAt_id t J).mul_const c
          exact ((hdiff (t * c) htc).hasDerivWithinAt.comp t hm
            (show Set.MapsTo (fun s => s * c) J (Icc 0 F.L) from fun s hs =>
              ⟨mul_nonneg hs.1 hc.le, (mul_le_of_le_one_left hc.le hs.2).trans hcL⟩)).const_mul (c ^ k)
        have h2 := h1.congr (fun s hs => ih (by omega) s hs) (ih (by omega) t ht)
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, h2.derivWithin (hJ t ht)]
        ring
    have hTc_fst : ContinuousOn (fun w : (Par × ℝ) × ℝ => T w.1) (S ×ˢ J) :=
      hTc.comp continuous_fst.continuousOn (fun w (hw : w ∈ S ×ˢ J) => hw.1)
    have hcont : ContinuousOn (fun w : (Par × ℝ) × ℝ =>
        T w.1 ^ j * iteratedDerivWithin j (F.B 0 w.1.1) (Icc 0 F.L) (U w.1 w.2)) (S ×ˢ J) :=
      (hTc_fst.pow j).mul
        ((hR.2.2 j hj).comp
          ((continuous_fst.comp continuous_fst).continuousOn.prodMk (continuous_snd.continuousOn.mul hTc_fst))
          (fun w (hw : w ∈ S ×ˢ J) => ⟨hw.1.1, mul_nonneg hw.2.1 (huc_in w.1.1 hw.1.1).1.le,
            (mul_le_of_le_one_left (huc_in w.1.1 hw.1.1).1.le hw.2.2).trans (huc_in w.1.1 hw.1.1).2.le⟩))
    exact hcont.congr fun w hw => hscale (F.B 0 w.1.1) (T w.1) (huc_in w.1.1 hw.1.1).1
      (huc_in w.1.1 hw.1.1).2.le (hR.2.1 w.1.1 hw.1.1) j hj w.2 hw.2
  -- Helper: smooth composition `JetFam S J k` for `1`-arg smooth functions on `Ioi 0`
  have hcomp1 : ∀ (k : ℕ) (Θ : ℝ → ℝ) (_hΘ : ContDiffOn ℝ k Θ (Ioi 0))
      (φ : Par × ℝ → ℝ → ℝ) (_hφ : JetFam S J k φ) (_hpos : ∀ p ∈ S, ∀ t ∈ J, 0 < φ p t),
      JetFam S J k (fun p t => Θ (φ p t)) := by
    intro k Θ hΘ φ hφ hpos
    have hW : IsOpen {x : Fin 1 → ℝ | 0 < x 0} := isOpen_lt continuous_const (continuous_apply 0)
    have hΘ' : ContDiffOn ℝ k (fun x : Fin 1 → ℝ => Θ (x 0)) {x : Fin 1 → ℝ | 0 < x 0} :=
      hΘ.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1)).contDiffOn (fun x hx => hx)
    exact (JetFam.comp hJ k hW hΘ' (φ := fun _ => φ) (fun _ => hφ) (fun p hp t ht => hpos p hp t ht))
  -- `gInt(U)` is `JetFam S J 4`
  obtain ⟨g, hHg⟩ := hH
  have hGpos : ∀ μ ∈ K, ∀ v ∈ Icc 0 F.L, 0 < F.G 0 μ v := fun μ hμ v hv =>
    lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb v hv)
  have hLG_pos : ∀ p ∈ S, ∀ t ∈ J, 0 < (F.L - U p t) * F.G 0 p.1 (U p t) := fun p hp t ht => by
    have hUle : U p t ≤ T p := mul_le_of_le_one_left (huc_in p.1 hp.1).1.le ht.2
    have hUle' : U p t ≤ uc p.1 - η / 2 := hUle
    exact mul_pos (by linarith [(huc_in p.1 hp.1).2])
      (hGpos p.1 hp.1 (U p t) ⟨mul_nonneg ht.1 (huc_in p.1 hp.1).1.le, hUle'.trans (huc_in p.1 hp.1).2.le⟩)
  have hsqrtLG : JetFam S J 4 (fun p t => Real.sqrt ((F.L - U p t) * F.G 0 p.1 (U p t))) :=
    hcomp1 4 Real.sqrt (fun x hx => (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt) _
      (JetFam.mul hJ 4 ((JetFam.const hJ (continuousOn_const (c := F.L)) 4).sub hJ hUJ) hG0_J) hLG_pos
  have ha_J : JetFam S J 4 (fun p t => softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2 (U p t)) := by
    have hinv := hcomp1 4 (fun x => (2 * x)⁻¹)
      (fun x (hx : 0 < x) => (contDiffAt_const.mul contDiffAt_id).inv (mul_pos two_pos hx).ne' |>.contDiffWithinAt) _
      hsqrtLG (fun p hp t ht => Real.sqrt_pos.mpr (hLG_pos p hp t ht))
    exact (JetFam.mul hJ 4 ((JetFam.const hJ continuousOn_snd 4).sub hJ hB0_J) hinv).congr
      fun p _ t _ => by unfold softPhysA; rw [div_eq_mul_inv]
  have ha_sq_pos : ∀ p ∈ S, ∀ t ∈ J, 0 < softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2 (U p t) ^ 2 - U p t :=
    fun p hp t ht => sub_pos.mpr (softPhysA_pos_and_sq_gt
      (lt_of_le_of_lt (mul_le_of_le_one_left (huc_in p.1 hp.1).1.le ht.2) (huc_in p.1 hp.1).2)
      (hGpos p.1 hp.1 (U p t) ⟨mul_nonneg ht.1 (huc_in p.1 hp.1).1.le,
        (mul_le_of_le_one_left (huc_in p.1 hp.1).1.le ht.2).trans (huc_in p.1 hp.1).2.le⟩)
      (hgeom p.1 hp.1 p.2 hp.2 (U p t) ⟨mul_nonneg ht.1 (huc_in p.1 hp.1).1.le,
        mul_le_of_le_one_left (huc_in p.1 hp.1).1.le ht.2⟩).1
      (hgeom p.1 hp.1 p.2 hp.2 (U p t) ⟨mul_nonneg ht.1 (huc_in p.1 hp.1).1.le,
        mul_le_of_le_one_left (huc_in p.1 hp.1).1.le ht.2⟩).2).2
  have hgInt_J : JetFam S J 4 (fun p t => Real.log (softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2 (U p t) +
      Real.sqrt (softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2 (U p t) ^ 2 - U p t))) := by
    have hsq := hcomp1 4 Real.sqrt (fun x hx => (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt) _
      (((JetFam.mul hJ 4 ha_J ha_J).congr fun p _ t _ => (sq _).symm).sub hJ hUJ) ha_sq_pos
    exact hcomp1 4 Real.log (fun x hx => (Real.contDiffAt_log.mpr (ne_of_gt hx)).contDiffWithinAt) _
      (ha_J.add hJ hsq) (fun p hp t ht => by
        have h1 := (softPhysA_pos_and_sq_gt
          (lt_of_le_of_lt (mul_le_of_le_one_left (huc_in p.1 hp.1).1.le ht.2) (huc_in p.1 hp.1).2)
          (hGpos p.1 hp.1 (U p t) ⟨mul_nonneg ht.1 (huc_in p.1 hp.1).1.le,
            (mul_le_of_le_one_left (huc_in p.1 hp.1).1.le ht.2).trans (huc_in p.1 hp.1).2.le⟩)
          (hgeom p.1 hp.1 p.2 hp.2 (U p t) ⟨mul_nonneg ht.1 (huc_in p.1 hp.1).1.le,
            mul_le_of_le_one_left (huc_in p.1 hp.1).1.le ht.2⟩).1
          (hgeom p.1 hp.1 p.2 hp.2 (U p t) ⟨mul_nonneg ht.1 (huc_in p.1 hp.1).1.le,
            mul_le_of_le_one_left (huc_in p.1 hp.1).1.le ht.2⟩).2).1
        positivity)
  -- Derivative of `Yt p` on `J`
  have hYt_diff : ∀ p ∈ S, DifferentiableOn ℝ (Yt p) J := fun p hp t ht => by
    have hYc : ContinuousOn (softWeberY F uc η Fstar p.1 p.2) (Icc 0 (T p)) :=
      hYcont'.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        (fun v hv => ⟨hp.1, hp.2, hv⟩)
    have hd := softWeberY_hasDerivWithinAt F ⟨g, hHg⟩ hR3 hFstar uc huc_in hgeom hp.1 hp.2 hYc
      ⟨mul_nonneg ht.1 (huc_in p.1 hp.1).1.le, mul_le_of_le_one_left (huc_in p.1 hp.1).1.le ht.2⟩
    have hm : HasDerivWithinAt (fun s : ℝ => s * T p) (T p) J t := by
      simpa using (hasDerivWithinAt_id t J).mul_const (T p)
    exact (hd.comp t hm (show Set.MapsTo (fun s => s * T p) J (Icc 0 (T p)) from fun s hs =>
      ⟨mul_nonneg hs.1 (huc_in p.1 hp.1).1.le,
        mul_le_of_le_one_left (huc_in p.1 hp.1).1.le hs.2⟩)).differentiableWithinAt
  have hYt_deq : ∀ p ∈ S, EqOn (derivWithin (Yt p) J)
      (fun t => T p * (2 * (Real.log (Yt p t + Real.sqrt (Yt p t ^ 2 - 4 * U p t)) - Real.log 2 -
        Real.log (softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2 (U p t) +
          Real.sqrt (softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2 (U p t) ^ 2 - U p t))) /
        Real.sqrt (Yt p t ^ 2 - 4 * U p t))) J := by
    intro p hp t ht
    have hYc : ContinuousOn (softWeberY F uc η Fstar p.1 p.2) (Icc 0 (T p)) :=
      hYcont'.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        (fun v hv => ⟨hp.1, hp.2, hv⟩)
    have hd := softWeberY_hasDerivWithinAt F ⟨g, hHg⟩ hR3 hFstar uc huc_in hgeom hp.1 hp.2 hYc
      ⟨mul_nonneg ht.1 (huc_in p.1 hp.1).1.le, mul_le_of_le_one_left (huc_in p.1 hp.1).1.le ht.2⟩
    have hm : HasDerivWithinAt (fun s : ℝ => s * T p) (T p) J t := by
      simpa using (hasDerivWithinAt_id t J).mul_const (T p)
    have hcomp := hd.comp t hm (show Set.MapsTo (fun s => s * T p) J (Icc 0 (T p)) from fun s hs =>
        ⟨mul_nonneg hs.1 (huc_in p.1 hp.1).1.le,
          mul_le_of_le_one_left (huc_in p.1 hp.1).1.le hs.2⟩)
    have hcomp' : HasDerivWithinAt (Yt p) _ J t := hcomp.congr (fun _ _ => rfl) rfl
    rw [hcomp'.derivWithin (hJ t ht)]
    dsimp only [Yt, U]
    ring
  -- Bootstrap step: `JetFam S J k Yt → JetFam S J (k + 1) Yt` for `k ≤ 3`
  have hboot : ∀ k ≤ 3, JetFam S J k Yt → JetFam S J (k + 1) Yt := by
    intro k hk hYk
    have hsqY_pos : ∀ p ∈ S, ∀ t ∈ J, 0 < Yt p t ^ 2 - 4 * U p t := fun p hp t ht => by
      have hu : U p t ∈ Icc 0 (T p) := ⟨mul_nonneg ht.1 (huc_in p.1 hp.1).1.le,
        mul_le_of_le_one_left (huc_in p.1 hp.1).1.le ht.2⟩
      have hf := (hYforb p.1 hp.1 p.2 hp.2 (U p t) hu).1
      rw [hYeq p.1 hp.1 p.2 hp.2 (U p t) hu] at hf
      dsimp only [Yt]; linarith
    have hsqY := hcomp1 k Real.sqrt (fun x hx => (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt) _
      (((JetFam.mul hJ k hYk hYk).congr fun p _ t _ => (sq _).symm).sub hJ
        (JetFam.mul hJ k (JetFam.const hJ (continuousOn_const (c := (4 : ℝ))) k) (hUJ.mono_order (by omega)))) hsqY_pos
    have hlogY := hcomp1 k Real.log (fun x hx => (Real.contDiffAt_log.mpr (ne_of_gt hx)).contDiffWithinAt) _
      (hYk.add hJ hsqY) (fun p hp t ht => by
        have hu : U p t ∈ Icc 0 (T p) := ⟨mul_nonneg ht.1 (huc_in p.1 hp.1).1.le,
          mul_le_of_le_one_left (huc_in p.1 hp.1).1.le ht.2⟩
        have hYp := (hYforb p.1 hp.1 p.2 hp.2 (U p t) hu).2
        rw [hYeq p.1 hp.1 p.2 hp.2 (U p t) hu] at hYp
        dsimp only [Yt]; positivity)
    have hinvS := hcomp1 k Inv.inv (fun x hx => (contDiffAt_id.inv (ne_of_gt hx)).contDiffWithinAt) _
      hsqY (fun p hp t ht => Real.sqrt_pos.mpr (hsqY_pos p hp t ht))
    have hrhs : JetFam S J k (fun p => derivWithin (Yt p) J) := by
      have h1 := JetFam.mul hJ k (JetFam.const hJ hTc k)
        (JetFam.mul hJ k
          (JetFam.mul hJ k (JetFam.const hJ (continuousOn_const (c := (2 : ℝ))) k)
            ((hlogY.sub hJ (JetFam.const hJ (continuousOn_const (c := Real.log 2)) k)).sub hJ
              (hgInt_J.mono_order (by omega))))
          hinvS)
      exact h1.congr fun p hp t ht => by rw [hYt_deq p hp ht]; simp only [div_eq_mul_inv]
    exact JetFam.of_deriv hJ hYt_cont hYt_diff hrhs
  have hYt0 : JetFam S J 0 Yt :=
    ⟨fun p hp => contDiffOn_zero.mpr (hYt_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨hp, ht⟩)),
     fun j hj => by
       obtain rfl : j = 0 := by omega
       exact hYt_cont.congr fun w _ => congrFun iteratedDerivWithin_zero w.2⟩
  have hYt4 : JetFam S J 4 Yt := hboot 3 le_rfl (hboot 2 (by norm_num) (hboot 1 (by norm_num) (hboot 0 (by norm_num) hYt0)))
  -- Uniform lower bound `t0 > 0` for `T p = uc p.1 - η / 2` on compact `S`
  obtain ⟨t0, ht0, hT_lb⟩ : ∃ t0 : ℝ, 0 < t0 ∧ ∀ p ∈ S, t0 ≤ T p := by
    rcases S.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun p hp => by rw [hemp] at hp; exact hp.elim⟩
    · obtain ⟨p0, hp0, hmin⟩ := hSc.exists_isMinOn hne hTc
      exact ⟨T p0, (huc_in p0.1 hp0.1).1, fun p hp => hmin hp⟩
  -- Uniform bound `M4t` on `iteratedDerivWithin k (Yt p) J t` for `k ≤ 4`
  have hbd : ∀ k ≤ 4, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ p ∈ S, ∀ t ∈ J, |iteratedDerivWithin k (Yt p) J t| ≤ Mk := by
    intro k hk
    rcases (S ×ˢ J).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun p hp t ht => by
        have : (p, t) ∈ S ×ˢ J := ⟨hp, ht⟩; rw [hemp] at this; exact this.elim⟩
    · obtain ⟨M, hM⟩ := (hSc.prod isCompact_Icc).exists_bound_of_continuousOn (hYt4.2 k hk)
      refine ⟨max M 0, le_max_right _ _, fun p hp t ht => ?_⟩
      have h1 : |iteratedDerivWithin k (Yt p) J t| ≤ M := by simpa [Real.norm_eq_abs] using hM (p, t) ⟨hp, ht⟩
      exact h1.trans (le_max_left _ _)
  obtain ⟨M0, hM0, h0⟩ := hbd 0 (by omega)
  obtain ⟨M1, hM1, h1⟩ := hbd 1 (by omega)
  obtain ⟨M2, hM2, h2⟩ := hbd 2 (by omega)
  obtain ⟨M3, hM3, h3⟩ := hbd 3 (by omega)
  obtain ⟨M4t, hM4t, h4⟩ := hbd 4 (by omega)
  set Mt := max (max (max M0 M1) (max M2 M3)) M4t
  have hMt : 0 ≤ Mt := le_trans hM4t (le_max_right _ _)
  set M4 := Mt * max 1 (t0⁻¹ ^ 4)
  have hM4 : 0 ≤ M4 := by positivity
  refine ⟨cF, CY, M4, hcF, hCY, hM4, ?_, ?_, hYcont', ?_, hYt4⟩
  · intro μ hμ X hX u hu
    rw [← hYeq μ hμ X hX u hu]
    exact ⟨(hYforb μ hμ X hX u hu).1, (hYforb μ hμ X hX u hu).2, hYle μ hμ X hX u hu⟩
  · intro μ hμ X hX u hu
    rw [← hYeq μ hμ X hX u hu]
    exact hmatch μ hμ X hX u hu
  · intro μ hμ X hX
    have hp : (μ, X) ∈ S := ⟨hμ, hX⟩
    have hTpos : 0 < T (μ, X) := (huc_in μ hμ).1
    have hYt_cd := hYt4.1 (μ, X) hp
    -- Unscale `softWeberY μ X u = Yt (μ, X) (u / T (μ, X))`
    have hunsc : EqOn (softWeberY F uc η Fstar μ X) (fun u => Yt (μ, X) (u / T (μ, X))) (Icc 0 (T (μ, X))) :=
      fun u _ => by dsimp only [Yt, U]; rw [div_mul_cancel₀ _ hTpos.ne']
    have hcd4 : ContDiffOn ℝ 4 (softWeberY F uc η Fstar μ X) (Icc 0 (T (μ, X))) :=
      (hYt_cd.comp (contDiffOn_id.div_const (T (μ, X)))
        (show Set.MapsTo (fun u => u / T (μ, X)) (Icc 0 (T (μ, X))) J from
          fun u hu => ⟨div_nonneg hu.1 hTpos.le, (div_le_one hTpos).mpr hu.2⟩)).congr hunsc
    refine ⟨hcd4, fun k hk u hu => ?_⟩
    have hscale_inv : ∀ j ≤ 4, ∀ v ∈ Icc 0 (T (μ, X)),
        iteratedDerivWithin j (softWeberY F uc η Fstar μ X) (Icc 0 (T (μ, X))) v =
          (T (μ, X))⁻¹ ^ j * iteratedDerivWithin j (Yt (μ, X)) J (v / T (μ, X)) := by
      intro j hj
      induction j with
      | zero => intro v hv; simp [iteratedDerivWithin_zero, hunsc hv]
      | succ j ih =>
        intro v hv
        have hud := uniqueDiffOn_Icc hTpos
        have hfk : ContDiffOn ℝ ((j + 1 : ℕ) : WithTop ℕ∞) (Yt (μ, X)) J := hYt_cd.of_le (by exact_mod_cast hj)
        have hdiff : DifferentiableOn ℝ (iteratedDerivWithin j (Yt (μ, X)) J) J :=
          hfk.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self j) hJ
        have hvJ : v / T (μ, X) ∈ J := ⟨div_nonneg hv.1 hTpos.le, (div_le_one hTpos).mpr hv.2⟩
        have h1 : HasDerivWithinAt (fun w => (T (μ, X))⁻¹ ^ j * iteratedDerivWithin j (Yt (μ, X)) J (w / T (μ, X)))
            ((T (μ, X))⁻¹ ^ j * (derivWithin (iteratedDerivWithin j (Yt (μ, X)) J) J (v / T (μ, X)) * (T (μ, X))⁻¹))
            (Icc 0 (T (μ, X))) v := by
          have hm : HasDerivWithinAt (fun w : ℝ => w / T (μ, X)) (T (μ, X))⁻¹ (Icc 0 (T (μ, X))) v := by
            simpa [div_eq_mul_inv] using (hasDerivWithinAt_id v (Icc 0 (T (μ, X)))).mul_const (T (μ, X))⁻¹
          exact ((hdiff (v / T (μ, X)) hvJ).hasDerivWithinAt.comp v hm
            (show Set.MapsTo (fun w => w / T (μ, X)) (Icc 0 (T (μ, X))) J from
              fun w hw => ⟨div_nonneg hw.1 hTpos.le, (div_le_one hTpos).mpr hw.2⟩)).const_mul _
        have h2 := h1.congr (fun w hw => ih (by omega) w hw) (ih (by omega) v hv)
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, h2.derivWithin (hud v hv)]
        ring
    rw [hscale_inv k hk u hu, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hTpos)]
    have huJ : u / T (μ, X) ∈ J := ⟨div_nonneg hu.1 hTpos.le, (div_le_one hTpos).mpr hu.2⟩
    have hMt_k : |iteratedDerivWithin k (Yt (μ, X)) J (u / T (μ, X))| ≤ Mt := by
      match k with
      | 0 => exact (h0 (μ, X) hp _ huJ).trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
      | 1 => exact (h1 (μ, X) hp _ huJ).trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
      | 2 => exact (h2 (μ, X) hp _ huJ).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
      | 3 => exact (h3 (μ, X) hp _ huJ).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
      | 4 => exact (h4 (μ, X) hp _ huJ).trans (le_max_right _ _)
    have hpow_le : (T (μ, X))⁻¹ ^ k ≤ max 1 (t0⁻¹ ^ 4) := by
      have hinv_le : (T (μ, X))⁻¹ ≤ t0⁻¹ := inv_anti₀ ht0 (hT_lb (μ, X) hp)
      rcases le_total t0⁻¹ 1 with hle1 | hge1
      · exact (pow_le_one₀ (inv_nonneg.mpr hTpos.le) (hinv_le.trans hle1)).trans (le_max_left _ _)
      · calc (T (μ, X))⁻¹ ^ k ≤ t0⁻¹ ^ k := pow_le_pow_left₀ (inv_nonneg.mpr hTpos.le) hinv_le k
          _ ≤ t0⁻¹ ^ 4 := pow_le_pow_right₀ hge1 hk
          _ ≤ max 1 (t0⁻¹ ^ 4) := le_max_right _ _
    rw [mul_comm]
    exact mul_le_mul hMt_k hpow_le (by positivity) hMt

/-- **Langer identity on the soft Weber interval**:
`softQQ0 F uc η Fstar μ X u = X - F.B 0 μ u` for `u ∈ Icc 0 (uc μ - η / 2)`. -/
lemma softWeberLanger_eq {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hH : HypOn F K) (hR : PrincipalReg F K 4)
    {η δ0 Fstar : ℝ} (hFstar : 0 < Fstar) (uc : Par → ℝ)
    (huc_in : ∀ μ ∈ K, 0 < uc μ - η / 2 ∧ uc μ - η / 2 < F.L)
    (hgeom : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
      Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0 ∧ 0 < X - F.B 0 μ u)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : |X - F.bandHi μ| ≤ δ0)
    (hYcd : ContDiffOn ℝ 4 (softWeberY F uc η Fstar μ X) (Icc 0 (uc μ - η / 2)))
    (hYforb : ∀ u ∈ Icc 0 (uc μ - η / 2), 4 * u < softWeberY F uc η Fstar μ X u ^ 2 ∧ 0 < softWeberY F uc η Fstar μ X u)
    {u : ℝ} (hu : u ∈ Icc 0 (uc μ - η / 2)) :
    softQQ0 F uc η Fstar μ X u = X - F.B 0 μ u := by
  obtain ⟨g, hHg⟩ := id hH
  set u2 := uc μ - η / 2
  have hu2in : 0 < u2 ∧ u2 < F.L := huc_in μ hμ
  have hGpos : ∀ v ∈ Icc 0 F.L, 0 < F.G 0 μ v := fun v hv =>
    lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb v hv)
  -- Prove on `Ioo 0 u2` via `weberLanger0_forb`, then extend to `Icc 0 u2` by continuity.
  have hopen : ∀ v ∈ Ioo 0 u2, softQQ0 F uc η Fstar μ X v = X - F.B 0 μ v := by
    intro v hv
    unfold softQQ0
    rw [bulkP0Ext_eq F μ hv.1.le, softWeberYExt_eq F uc η Fstar μ X ⟨hv.1.le, hv.2.le⟩]
    have hmem : Icc 0 u2 ∈ 𝓝 v := Icc_mem_nhds hv.1 hv.2
    have heq_nhds : softWeberYExt F uc η Fstar μ X =ᶠ[𝓝 v] softWeberY F uc η Fstar μ X :=
      Filter.eventually_of_mem hmem (fun w hw => softWeberYExt_eq F uc η Fstar μ X hw)
    have hode := softWeberY_hasDerivWithinAt F hH (principalReg_mono hR (by norm_num : 3 ≤ 4))
      hFstar uc huc_in hgeom hμ hX hYcd.continuousOn ⟨hv.1.le, hv.2.le⟩
    have hderiv_eq : deriv (softWeberYExt F uc η Fstar μ X) v =
        2 * (Real.log (softWeberY F uc η Fstar μ X v + Real.sqrt (softWeberY F uc η Fstar μ X v ^ 2 - 4 * v))
          - Real.log 2 - Real.log (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X v +
            Real.sqrt (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X v ^ 2 - v))) /
          Real.sqrt (softWeberY F uc η Fstar μ X v ^ 2 - 4 * v) := by
      rw [heq_nhds.deriv_eq, (hode.hasDerivAt hmem).deriv]
    rw [hderiv_eq]
    have hP0 : 0 < Real.sqrt ((F.L - v) * F.G 0 μ v) :=
      Real.sqrt_pos.mpr (mul_pos (by linarith [hv.2, hu2in.2]) (hGpos v ⟨hv.1.le, hv.2.le.trans hu2in.2.le⟩))
    have hphys := softPhysA_pos_and_sq_gt (lt_of_le_of_lt hv.2.le hu2in.2)
      (hGpos v ⟨hv.1.le, hv.2.le.trans hu2in.2.le⟩) (hgeom μ hμ X hX v ⟨hv.1.le, hv.2.le⟩).1
      (hgeom μ hμ X hX v ⟨hv.1.le, hv.2.le⟩).2
    have hrat : 1 ≤ 1 * (X - F.B 0 μ v) / (2 * Real.sqrt v * Real.sqrt ((F.L - v) * F.G 0 μ v)) := by
      rw [one_mul]
      have hEq : (X - F.B 0 μ v) / (2 * Real.sqrt v * Real.sqrt ((F.L - v) * F.G 0 μ v)) =
          softPhysA F.L (F.G 0 μ) (F.B 0 μ) X v / Real.sqrt v := by
        unfold softPhysA; ring
      rw [hEq, one_le_div (Real.sqrt_pos.mpr hv.1)]
      have hsq : Real.sqrt v ^ 2 < softPhysA F.L (F.G 0 μ) (F.B 0 μ) X v ^ 2 := by
        rw [Real.sq_sqrt hv.1.le]; exact hphys.2
      nlinarith only [hsq, hphys.1, Real.sqrt_nonneg v]
    refine weberLanger0_forb (ε := 1) (Or.inl rfl) hv.1 (hYforb v ⟨hv.1.le, hv.2.le⟩).1
      (by simpa using (hYforb v ⟨hv.1.le, hv.2.le⟩).2) hP0 hrat ?_
    simp only [one_mul]
    rw [arccoshR_div_two_sqrt hv.1 (hYforb v ⟨hv.1.le, hv.2.le⟩).1.le (hYforb v ⟨hv.1.le, hv.2.le⟩).2]
    have hEq2 : (X - F.B 0 μ v) / (2 * Real.sqrt v * Real.sqrt ((F.L - v) * F.G 0 μ v)) =
        softPhysA F.L (F.G 0 μ) (F.B 0 μ) X v / Real.sqrt v := by unfold softPhysA; ring
    rw [hEq2]
    have hlog2 : arccoshR (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X v / Real.sqrt v) =
        Real.log (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X v +
          Real.sqrt (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X v ^ 2 - v)) - (1 / 2) * Real.log v := by
      unfold arccoshR
      have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv.1
      have hsq : (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X v / Real.sqrt v) ^ 2 - 1 =
          (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X v ^ 2 - v) / v := by
        rw [div_pow, Real.sq_sqrt hv.1.le]; field_simp [hv.1.ne']
      have hpa_pos : 0 < softPhysA F.L (F.G 0 μ) (F.B 0 μ) X v := hphys.1
      rw [hsq, Real.sqrt_div (by linarith [hphys.2]), ← add_div,
        Real.log_div (by positivity) hsv.ne', Real.log_sqrt hv.1.le]
      ring
    rw [hlog2]
    have hsq4 : Real.sqrt (softWeberY F uc η Fstar μ X v ^ 2 / 4 - v) =
        Real.sqrt (softWeberY F uc η Fstar μ X v ^ 2 - 4 * v) / 2 := by
      rw [show softWeberY F uc η Fstar μ X v ^ 2 / 4 - v = (softWeberY F uc η Fstar μ X v ^ 2 - 4 * v) / 4 by ring,
        Real.sqrt_div (by linarith [(hYforb v ⟨hv.1.le, hv.2.le⟩).1]), show Real.sqrt 4 = 2 by norm_num]
    rw [hsq4]
    have hne : Real.sqrt (softWeberY F uc η Fstar μ X v ^ 2 - 4 * v) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith [(hYforb v ⟨hv.1.le, hv.2.le⟩).1])).ne'
    field_simp [hne]
    ring
  -- Continuity on `Icc 0 u2` extends `hopen` to the endpoints `0` and `u2`
  have hYext_cd : ∀ v ∈ Icc 0 u2, ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (softWeberYExt F uc η Fstar μ X) v := by
    have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ 4, ∀ v ∈ Icc 0 u2, |iteratedDerivWithin k (softWeberY F uc η Fstar μ X) (Icc 0 u2) v| ≤ M := by
      have hbd : ∀ k ≤ 4, ∃ Mk : ℝ, ∀ v ∈ Icc 0 u2, |iteratedDerivWithin k (softWeberY F uc η Fstar μ X) (Icc 0 u2) v| ≤ Mk :=
        fun k hk => by
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (hYcd.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) (uniqueDiffOn_Icc hu2in.1))
          exact ⟨M, fun v hv => by simpa [Real.norm_eq_abs] using hM v hv⟩
      choose Mk hMk using hbd
      exact ⟨max 0 (max (max (Mk 0 (by omega)) (Mk 1 (by omega))) (max (max (Mk 2 (by omega)) (Mk 3 (by omega))) (Mk 4 (by omega)))),
        le_max_left _ _, fun k hk v hv => by
          match k with
          | 0 => exact (hMk 0 (by omega) v hv).trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
          | 1 => exact (hMk 1 (by omega) v hv).trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
          | 2 => exact (hMk 2 (by omega) v hv).trans ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
          | 3 => exact (hMk 3 (by omega) v hv).trans ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
          | 4 => exact (hMk 4 (by omega) v hv).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
    obtain ⟨M, hM0, hM⟩ := hM
    exact (hestenes4Both_c4_bsb hu2in.1 hM0 hYcd hM (by linarith [hu2in.1]) (by linarith [hu2in.1])).1
  have hP0_cd : ContinuousOn (bulkP0Ext F μ) (Icc 0 u2) := by
    have h1 : ContinuousOn (fun v => Real.sqrt ((F.L - v) * F.G 0 μ v)) (Icc 0 u2) :=
      ((continuousOn_const.sub continuousOn_id).mul ((hR.1.1 μ hμ).continuousOn.mono (Icc_subset_Icc le_rfl hu2in.2.le))).sqrt
    exact h1.congr fun v hv => bulkP0Ext_eq F μ hv.1
  have hQ_cont : ContinuousOn (fun v => softQQ0 F uc η Fstar μ X v - (X - F.B 0 μ v)) (Icc 0 u2) := by
    have hL_cont : ContinuousOn (fun v => weberLanger0 (softWeberYExt F uc η Fstar μ X v)
        (deriv (softWeberYExt F uc η Fstar μ X) v) v) (Icc 0 u2) := fun v hv =>
      (weberLanger0_contDiffAt (n := 0) ((hYext_cd v hv).of_le (by norm_num))).continuousAt.continuousWithinAt
    exact (hP0_cd.mul hL_cont).sub (continuousOn_const.sub ((hR.2.1 μ hμ).continuousOn.mono (Icc_subset_Icc le_rfl hu2in.2.le)))
  have hcl : IsClosed {v ∈ Icc 0 u2 | softQQ0 F uc η Fstar μ X v - (X - F.B 0 μ v) = 0} :=
    hQ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hsub : Ioo 0 u2 ⊆ {v ∈ Icc 0 u2 | softQQ0 F uc η Fstar μ X v - (X - F.B 0 μ v) = 0} :=
    fun v hv => ⟨⟨hv.1.le, hv.2.le⟩, sub_eq_zero.mpr (hopen v hv)⟩
  have hclos : Icc 0 u2 ⊆ {v ∈ Icc 0 u2 | softQQ0 F uc η Fstar μ X v - (X - F.B 0 μ v) = 0} := by
    have h1 : closure (Ioo 0 u2) ⊆ {v ∈ Icc 0 u2 | softQQ0 F uc η Fstar μ X v - (X - F.B 0 μ v) = 0} :=
      closure_minimal hsub hcl
    rwa [closure_Ioo hu2in.1.ne] at h1
  exact sub_eq_zero.mp (hclos hu).2

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.softWeberY_c4_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms softWeberY_c4_bound

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.softWeberLanger_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms softWeberLanger_eq

end FormalResearch.JacobiEigenvectors.Charts
