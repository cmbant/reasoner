module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkTurn

/-!
# Paper J, WP3b: global bulk Weber–Langer coordinate `Y(u; X)` through the hard-edge collision

Assembles the global bulk Weber–Langer coordinate `Y(u; X)` (`bulkWeberY`) and turning-point
factor `H_Z(u; X)` (`bulkWeberHz`) on `[0, c + σ]` for `(μ, X) ∈ K × [Jlo, Jhi]`, allowing the
hard-edge collision `X = B_0(0)` (`u_- = 0`) inside `[Jlo, Jhi]`.

Headline theorem: `exists_bulk_weber_coord`, discharging the coordinate fields of `BulkWeberCore`
(`Y`, `Hz`, `turn_eq`, `Hz_lb`, `matchF`, `matchO`, `Y_bound`) together with joint continuity in
`(μ, X, u)` and uniform `C^3` regularity in `u` (`prop:cha-halfrow`, `lem:cha-weber-coord`,
`eq:tha-matchF`, `eq:tha-matchO`, `eq:smo-SWC.15`, `lem:smo-budget` (b)).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

section BulkAssembly

variable {Par : Type*} [TopologicalSpace Par]

/-- The turning-point factor `H_Z(u; X)` in `4 u - Y^2 = (u - u_-) H_Z`, defined via the exact
removable limit `Hfac 0 ρ η_*` at `u = u_-` and `(4 u - Y^2) / (u - u_-)` away from `u_-`. -/
def bulkWeberHz (F : SymbolFamily Par) (μ : Par) (X u : ℝ) : ℝ :=
  if u = F.uMinus μ X then
    Hfac 0 (bulkRho F μ X) (etaStar (bulkRho F μ X) (deriv (bulkQExt F μ X) (F.uMinus μ X)))
  else
    (4 * u - bulkWeberY F μ X u ^ 2) / (u - F.uMinus μ X)

/-! ### 1. Local `C^3` transfer & 2D uniform `iteratedFDeriv` bound -/

/-- If `f` agrees with `g` on `𝓝[I] u`, `g` is `C^3` at `u`, and `I` has `UniqueDiffOn ℝ I`,
then `f` is `C^3` within `I` at `u` and its iterated derivatives within `I` up to order `3`
equal `iteratedDeriv k g u`. -/
lemma contDiffWithinAt_and_iteratedDerivWithin_of_eventuallyEq {f g : ℝ → ℝ} {I : Set ℝ} {u : ℝ}
    (hU : UniqueDiffOn ℝ I) (hu : u ∈ I) (hfg : f =ᶠ[𝓝[I] u] g) (hg : ContDiffAt ℝ 3 g u) :
    ContDiffWithinAt ℝ 3 f I u ∧
    ∀ k ≤ 3, iteratedDerivWithin k f I u = iteratedDeriv k g u := by
  refine ⟨hg.contDiffWithinAt.congr_of_eventuallyEq hfg (hfg.self_of_nhdsWithin hu), ?_⟩
  have hcd_j : ∀ j ≤ 2, ∀ᶠ s in 𝓝 u, DifferentiableAt ℝ (iteratedDeriv j g) s := by
    intro j hj
    have h0 : ∀ᶠ s in 𝓝 u, ContDiffAt ℝ 3 g s := hg.eventually (by simp)
    have hcd1 : ContDiffAt ℝ 2 (deriv g) u := by
      have hfd := hg.fderiv_right (m := (2 : ℕ∞)) (by norm_num)
      have heq : deriv g = fun s => fderiv ℝ g s 1 := funext fun s => rfl
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.of_le le_top).contDiffAt.comp u hfd
    have h1 : ∀ᶠ s in 𝓝 u, ContDiffAt ℝ 2 (deriv g) s := hcd1.eventually (by simp)
    have hcd2 : ContDiffAt ℝ 1 (deriv (deriv g)) u := by
      have hfd := hcd1.fderiv_right (m := (1 : ℕ∞)) (by norm_num)
      have heq : deriv (deriv g) = fun s => fderiv ℝ (deriv g) s 1 := funext fun s => rfl
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.of_le le_top).contDiffAt.comp u hfd
    have h2 : ∀ᶠ s in 𝓝 u, ContDiffAt ℝ 1 (deriv (deriv g)) s := hcd2.eventually (by simp)
    interval_cases j
    · filter_upwards [h0] with s hs; simpa only [iteratedDeriv_zero] using hs.differentiableAt (by decide)
    · filter_upwards [h1] with s hs; simpa only [iteratedDeriv_one] using hs.differentiableAt (by decide)
    · filter_upwards [h2] with s hs
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hs.differentiableAt one_ne_zero
  have heq : ∀ k ≤ 3, iteratedDerivWithin k f I =ᶠ[𝓝[I] u] iteratedDeriv k g := by
    intro k hk
    induction k with
    | zero =>
      filter_upwards [hfg] with s hs
      simpa only [iteratedDerivWithin_zero, iteratedDeriv_zero] using hs
    | succ j ih =>
      have hsub := ih (by omega)
      filter_upwards [eventually_eventually_nhdsWithin.mpr hsub,
        nhdsWithin_le_nhds (hcd_j j (by omega)), self_mem_nhdsWithin] with s hfs hdg hsI
      rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
      rw [Filter.EventuallyEq.derivWithin_eq hfs (hfs.self_of_nhdsWithin hsI)]
      exact hdg.hasDerivAt.hasDerivWithinAt.derivWithin (hU s hsI)
  intro k hk
  exact (heq k hk).self_of_nhdsWithin hu

/-- Uniform `iteratedFDeriv` bound on a compact subset of an open set in `ℝ × ℝ`. -/
lemma exists_uniform_iteratedFDeriv_bound_2d {F : ℝ × ℝ → ℝ} {U S : Set (ℝ × ℝ)}
    (hUo : IsOpen U) (hSc : IsCompact S) (hSU : S ⊆ U) (hF : ContDiffOn ℝ 3 F U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 3, ∀ q ∈ S, ‖iteratedFDeriv ℝ k F q‖ ≤ C := by
  have hk_bd : ∀ k ≤ 3, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ q ∈ S, ‖iteratedFDeriv ℝ k F q‖ ≤ Ck := by
    intro k hk
    have hcont : ContinuousOn (fun q => ‖iteratedFDeriv ℝ k F q‖) S := by
      have h1 : ContinuousOn (iteratedFDerivWithin ℝ k F U) U :=
        hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hUo.uniqueDiffOn
      have h2 : ContinuousOn (fun q => ‖iteratedFDerivWithin ℝ k F U q‖) S := (h1.mono hSU).norm
      exact h2.congr fun q hq => by dsimp only; rw [iteratedFDerivWithin_of_isOpen k hUo (hSU hq)]
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨0, le_rfl, fun _ hq => False.elim hq⟩
    · obtain ⟨q0, _, hmax⟩ := hSc.exists_isMaxOn hSne hcont
      exact ⟨‖iteratedFDeriv ℝ k F q0‖, norm_nonneg _, fun q hq => isMaxOn_iff.mp hmax q hq⟩
  obtain ⟨C0, hC0, hb0⟩ := hk_bd 0 (by omega)
  obtain ⟨C1, _, hb1⟩ := hk_bd 1 (by omega)
  obtain ⟨C2, _, hb2⟩ := hk_bd 2 (by omega)
  obtain ⟨C3, _, hb3⟩ := hk_bd 3 (by omega)
  refine ⟨max (max C0 C1) (max C2 C3), le_trans hC0 (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun k hk q hq => ?_⟩
  interval_cases k
  · exact (hb0 q hq).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact (hb1 q hq).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact (hb2 q hq).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (hb3 q hq).trans (le_trans (le_max_right _ _) (le_max_right _ _))

/-- `L_osc (u, q) = Real.arccos (q / (2 * √u))` is `C^3` on `{ (u, q) | 0 < u ∧ q^2 < 4 * u }`. -/
lemma arccos_div_two_sqrt_contDiffOn3 :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ => Real.arccos (p.2 / (2 * Real.sqrt p.1)))
      {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < 4 * p.1} := by
  have hden : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => 2 * Real.sqrt p.1)
      {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < 4 * p.1} :=
    contDiffOn_const.mul (contDiffOn_fst.sqrt (fun p hp => hp.1.ne'))
  have hrat : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => p.2 / (2 * Real.sqrt p.1))
      {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < 4 * p.1} :=
    contDiffOn_snd.div hden (fun p hp => (by have := hp.1; positivity : 0 < 2 * Real.sqrt p.1).ne')
  intro p hp
  have hsq : (2 * Real.sqrt p.1) ^ 2 = 4 * p.1 := by rw [mul_pow, Real.sq_sqrt hp.1.le]; ring
  have hlt1 : |p.2 / (2 * Real.sqrt p.1)| < 1 := by
    rw [abs_div, abs_of_pos (by have := hp.1; positivity : 0 < 2 * Real.sqrt p.1), div_lt_one (by have := hp.1; positivity)]
    have h1 : |p.2| ^ 2 < (2 * Real.sqrt p.1) ^ 2 := by rw [sq_abs, hsq]; exact hp.2
    nlinarith only [h1, abs_nonneg p.2, Real.sqrt_nonneg p.1]
  have h1 : p.2 / (2 * Real.sqrt p.1) ≠ -1 := fun h => by rw [h] at hlt1; norm_num at hlt1
  have h2 : p.2 / (2 * Real.sqrt p.1) ≠ 1 := fun h => by rw [h] at hlt1; norm_num at hlt1
  have hrew : (fun q : ℝ × ℝ => Real.arccos (q.2 / (2 * Real.sqrt q.1))) =
      fun q : ℝ × ℝ => Real.pi / 2 - Real.arcsin (q.2 / (2 * Real.sqrt q.1)) := by
    ext q; exact Real.arccos_eq_pi_div_two_sub_arcsin _
  rw [hrew]
  have harcsin : ContDiffWithinAt ℝ 3 (fun q : ℝ × ℝ => Real.arcsin (q.2 / (2 * Real.sqrt q.1)))
      {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < 4 * p.1} p :=
    ContDiffAt.comp_contDiffWithinAt (g := Real.arcsin) p ((Real.contDiffAt_arcsin h1 h2).of_le le_top) (hrat p hp)
  exact contDiffWithinAt_const.sub harcsin

/-- `L_forb (u, q) = Real.log (q + √(q^2 - 4 u)) - Real.log 2` is `C^3` on `{ (u, q) | 0 < q ∧ 4 * u < q^2 }`. -/
lemma log_add_sqrt_sub_four_contDiffOn3 :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ => Real.log (p.2 + Real.sqrt (p.2 ^ 2 - 4 * p.1)) - Real.log 2)
      {p : ℝ × ℝ | 0 < p.2 ∧ 4 * p.1 < p.2 ^ 2} := by
  have hrad : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => p.2 ^ 2 - 4 * p.1)
      {p : ℝ × ℝ | 0 < p.2 ∧ 4 * p.1 < p.2 ^ 2} :=
    (contDiffOn_snd.pow 2).sub (contDiffOn_const.mul contDiffOn_fst)
  have hsq : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => Real.sqrt (p.2 ^ 2 - 4 * p.1))
      {p : ℝ × ℝ | 0 < p.2 ∧ 4 * p.1 < p.2 ^ 2} :=
    hrad.sqrt (fun p hp => (sub_pos.mpr hp.2).ne')
  exact ((contDiffOn_snd.add hsq).log (fun p hp =>
    (by have := hp.1; linarith [Real.sqrt_nonneg (p.2 ^ 2 - 4 * p.1)] : 0 < p.2 + Real.sqrt (p.2 ^ 2 - 4 * p.1)).ne')).sub
    contDiffOn_const

/-! ### 2. Away from the turning point: oscillatory side `u ≥ u_- + x0 / 2` -/

set_option maxHeartbeats 400000 in
/-- On the oscillatory away-from-turn region `S_osc := { (p, u) ∈ P ×ˢ Icc 0 (c + σ) | u_- p + x0 / 2 ≤ u }`:
joint continuity of `bulkWeberY`, uniform lower bound `cH2 ≤ (4 u - Y^2) / (u - u_-)`, and for each
`(p, u) ∈ S_osc` a local `C^3` extension with uniform derivative bounds `≤ M_osc` for `k ≤ 3`. -/
private lemma bulk_osc_away_reg {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ x0 : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hx0_pos : 0 < x0) (hx0_lt : x0 < min ((c + σ) / 32) (σ / 2)) :
    let P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi
    let S_osc : Set ((Par × ℝ) × ℝ) := {q | q ∈ P ×ˢ Icc 0 (c + σ) ∧ F.uMinus q.1.1 q.1.2 + x0 / 2 ≤ q.2}
    ∃ cH2 M_osc : ℝ, 0 < cH2 ∧ 0 ≤ M_osc ∧
      ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkWeberY F q.1.1 q.1.2 q.2) S_osc ∧
      (∀ q ∈ S_osc, cH2 ≤ (4 * q.2 - bulkWeberY F q.1.1 q.1.2 q.2 ^ 2) / (q.2 - F.uMinus q.1.1 q.1.2)) ∧
      (∀ q ∈ S_osc, ∃ g : ℝ → ℝ,
        bulkWeberY F q.1.1 q.1.2 =ᶠ[𝓝[Icc 0 (c + σ)] q.2] g ∧
        ContDiffAt ℝ 3 g q.2 ∧
        ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), |iteratedDeriv k g q.2| ≤ M_osc) := by
  intro P S_osc
  have hP_comp : IsCompact P := hK.prod isCompact_Icc
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have hctop_pos : 0 < c + σ := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  rcases P.eq_empty_or_nonempty with hP_emp | hP_ne
  · have hS_emp : S_osc = ∅ := by
      ext q; simp only [S_osc, mem_ofPred_eq, mem_prod, mem_empty_iff_false, iff_false]
      rintro ⟨⟨hp, _⟩, _⟩; exact Set.eq_empty_iff_forall_notMem.mp hP_emp q.1 hp
    exact ⟨1, 0, one_pos, le_rfl, by rw [hS_emp]; exact continuousOn_empty _,
      fun q hq => False.elim (by rw [hS_emp] at hq; exact hq),
      fun q hq => False.elim (by rw [hS_emp] at hq; exact hq)⟩
  have hum_c : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) P :=
    bulk_uMinus_continuousOn hhyp hreg2 hband hgeom hoverlap
  -- Step 1: Choose `ε_R > 0` with `c + σ + ε_R < F.L` such that `Tfun > 0` on `[u_- + x0 / 3, c + σ + ε_R]`
  have hT_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => Tfun F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2 q.2)
      (P ×ˢ Icc 0 F.L) := by
    unfold Tfun E0
    have hG_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => F.G 0 q.1.1 q.2) (P ×ˢ Icc 0 F.L) := by
      have := (hreg.1.2 0 (Nat.zero_le 4)).comp
        (((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn (s := P ×ˢ Icc 0 F.L))
        (fun q hq => ⟨hq.1.1, hq.2⟩)
      simpa only [Function.comp_def, iteratedDerivWithin_zero] using this
    have hB_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => F.B 0 q.1.1 q.2) (P ×ˢ Icc 0 F.L) := by
      have := (hreg.2.2 0 (Nat.zero_le 4)).comp
        (((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn (s := P ×ˢ Icc 0 F.L))
        (fun q hq => ⟨hq.1.1, hq.2⟩)
      simpa only [Function.comp_def, iteratedDerivWithin_zero] using this
    have hX_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => q.1.2) (P ×ˢ Icc 0 F.L) :=
      (continuous_snd.comp continuous_fst).continuousOn
    exact (continuousOn_const.mul ((continuousOn_snd.mul (continuousOn_const.sub continuousOn_snd)).mul hG_c)).sub
      ((hX_c.sub hB_c).pow 2)
  let cR0 : ℝ := (c + σ + F.L) / 2
  have hcR0_gt : c + σ < cR0 := by simp only [cR0]; linarith [hgeom.2.2.2]
  have hcR0_lt : cR0 < F.L := by simp only [cR0]; linarith [hgeom.2.2.2]
  have hεR_ex : ∃ εR : ℝ, 0 < εR ∧ c + σ + εR ≤ cR0 ∧
      ∀ p ∈ P, ∀ u ∈ Icc (F.uMinus p.1 p.2 + x0 / 3) (c + σ + εR),
        0 < Tfun F.L (F.G 0 p.1) (F.B 0 p.1) p.2 u := by
    have hDom_comp : IsCompact (P ×ˢ Icc (c + σ) cR0) := hP_comp.prod isCompact_Icc
    have : CompactSpace ↑(P ×ˢ Icc (c + σ) cR0) := isCompact_iff_compactSpace.mp hDom_comp
    let hT_sub : ContinuousOn (fun q : (Par × ℝ) × ℝ => Tfun F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2 q.2)
        (P ×ˢ Icc (c + σ) cR0) :=
      hT_c.mono (Set.prod_mono_right (Icc_subset_Icc hctop_pos.le hcR0_lt.le))
    let Sbad : Set ↑(P ×ˢ Icc (c + σ) cR0) := {q | Tfun F.L (F.G 0 q.1.1.1) (F.B 0 q.1.1.1) q.1.1.2 q.1.2 ≤ 0}
    have hSbad_cl : IsClosed Sbad := isClosed_le hT_sub.domRestrict continuous_const
    let B : Set ℝ := (fun q : (Par × ℝ) × ℝ => q.2) '' (Subtype.val '' Sbad)
    have hB_cl : IsClosed B := ((hSbad_cl.isCompact.image continuous_subtype_val).image (by fun_prop)).isClosed
    have hnot : c + σ ∉ B := by
      rintro ⟨q, ⟨⟨q', hq'm⟩, hle, rfl⟩, hqeq⟩
      change q'.2 = c + σ at hqeq
      change Tfun F.L (F.G 0 q'.1.1) (F.B 0 q'.1.1) q'.1.2 q'.2 ≤ 0 at hle
      have hup := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hq'm.1.1 hq'm.1.2
      have hpos := hup.2.2.2.2.1 (c + σ) ⟨by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1], le_rfl⟩
      rw [hqeq] at hle; linarith
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hB_cl.isOpen_compl (c + σ) hnot
    refine ⟨min (cR0 - (c + σ)) (δ / 2), lt_min (by linarith) (half_pos hδ_pos), by linarith [min_le_left (cR0 - (c + σ)) (δ / 2)], ?_⟩
    intro p hp u hu
    rcases le_or_gt u (c + σ) with hle | hgt
    · have hup := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp.1 hp.2
      exact hup.2.2.2.2.1 u ⟨by linarith [hu.1], hle⟩
    · by_contra hle0; push Not at hle0
      have hu_icc : u ∈ Icc (c + σ) cR0 := ⟨hgt.le, hu.2.trans (by linarith [min_le_left (cR0 - (c + σ)) (δ / 2)])⟩
      have hu_B : u ∈ B := ⟨(p, u), ⟨⟨(p, u), ⟨hp, hu_icc⟩⟩, hle0, rfl⟩, rfl⟩
      have hu_ball : u ∈ Metric.ball (c + σ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        have : u - (c + σ) ≤ δ / 2 := by linarith [hu.2, min_le_right (cR0 - (c + σ)) (δ / 2)]
        linarith
      exact hball hu_ball hu_B
  obtain ⟨εR, hεR_pos, hεR_le, hT_pos_ext⟩ := hεR_ex
  let c_ext : ℝ := c + σ + εR
  have hcext_lt : c_ext < F.L := lt_of_le_of_lt hεR_le hcR0_lt
  have hcext_pos : 0 < c_ext := by simp only [c_ext]; linarith
  -- Step 2: Extended `S_osc_ext := { (p, u) ∈ P ×ˢ Icc 0 c_ext | u_- p + x0 / 3 ≤ u }` is compact!
  let S_ext : Set ((Par × ℝ) × ℝ) := {q | q ∈ P ×ˢ Icc 0 c_ext ∧ F.uMinus q.1.1 q.1.2 + x0 / 3 ≤ q.2}
  have hS_ext_comp : IsCompact S_ext := by
    have hDom : IsCompact (P ×ˢ Icc 0 c_ext) := hP_comp.prod isCompact_Icc
    have : CompactSpace ↑(P ×ˢ Icc 0 c_ext) := isCompact_iff_compactSpace.mp hDom
    have hcl : IsClosed {q : ↑(P ×ˢ Icc 0 c_ext) | F.uMinus q.1.1.1 q.1.1.2 + x0 / 3 ≤ q.1.2} :=
      isClosed_le (((hum_c.comp continuous_fst.continuousOn
        (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ P ×ˢ Icc 0 c_ext) => hq.1)).add continuousOn_const).domRestrict)
        (continuous_snd.comp continuous_subtype_val)
    have heq : S_ext = Subtype.val '' {q : ↑(P ×ˢ Icc 0 c_ext) | F.uMinus q.1.1.1 q.1.1.2 + x0 / 3 ≤ q.1.2} := by
      ext q; simp only [S_ext, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
      tauto
    rw [heq]; exact hcl.isCompact.image continuous_subtype_val
  have hS_sub : S_osc ⊆ S_ext := fun q hq =>
    ⟨⟨hq.1.1, hq.1.2.1, by simp only [c_ext]; linarith [hq.1.2.2]⟩, by linarith [hq.2]⟩
  -- Step 3: On `S_ext`, `thetaL` is jointly continuous (directly from `thetaL_continuousOn` with `σ + εR`!)
  have hgeom_ext : 0 < c' ∧ c' < c ∧ 0 < σ + εR ∧ c + (σ + εR) < F.L :=
    ⟨hgeom.1, hgeom.2.1, by linarith [hgeom.2.2.1], by linarith [hcext_lt]⟩
  have hcext_eq : c + (σ + εR) = c_ext := by simp only [c_ext]; ring
  have hth_c_ext : ContinuousOn (fun q : (Par × ℝ) × ℝ => thetaL F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2 q.2)
      (P ×ˢ Icc 0 c_ext) := by
    have h1 := thetaL_continuousOn (Jlo := Jlo) (Jhi := Jhi) hhyp hreg hgeom_ext
    rwa [hcext_eq] at h1
  -- Step 4: On `S_ext`, `0 < thetaL < π * u`, so `Y_ext p u` is uniquely defined by `Omod u y = thetaL u`
  -- with `|Y_ext p u| < 2 * √u`, jointly continuous on `S_ext`, and equals `bulkWeberY` on `S_osc`!
  have hth_strict : ∀ q ∈ S_ext, 0 < q.2 ∧
      0 < thetaL F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2 q.2 ∧
      thetaL F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2 q.2 < Real.pi * q.2 := by
    intro q hq
    have hup := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hq.1.1.1 hq.1.1.2
    have hq2_pos : 0 < q.2 := by linarith [hup.1, hq.2, hx0_pos]
    -- On `Icc (u_- + x0 / 4) (u_- + x0 / 3)`, `Tfun > 0`, so `arccos(...) ∈ (0, π)`!
    let u1 := F.uMinus q.1.1 q.1.2 + x0 / 4
    let u2 := F.uMinus q.1.1 q.1.2 + x0 / 3
    have hu1_lt : u1 < u2 := by simp only [u1, u2]; linarith
    have hu2_le : u2 ≤ q.2 := hq.2
    have hu2_le_c : u2 ≤ c + σ := by
      have : x0 < σ / 2 := lt_of_lt_of_le hx0_lt (min_le_right _ _)
      simp only [u2]; linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1]
    have hT_pos_seg : ∀ s ∈ Icc u1 u2, 0 < Tfun F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2 s := fun s hs =>
      hup.2.2.2.2.1 s ⟨by simp only [u1] at hs; linarith [hs.1], hs.2.trans hu2_le_c⟩
    have hcont_seg : ContinuousOn
        (fun s => Real.arccos ((q.1.2 - F.B 0 q.1.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s)))) (Icc u1 u2) := by
      refine Real.continuous_arccos.comp_continuousOn ?_
      refine (continuousOn_const.sub ((hreg.2.1 q.1.1 hq.1.1.1).continuousOn.mono
        (Icc_subset_Icc (by simp only [u1]; linarith [hup.1]) (hu2_le_c.trans hgeom.2.2.2.le)))).div ?_ ?_
      · refine continuousOn_const.mul (ContinuousOn.sqrt ?_)
        have hE_c : ContinuousOn (E0 F.L (F.G 0 q.1.1)) (Icc 0 F.L) := by
          unfold E0; exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (hreg.1.1 q.1.1 hq.1.1.1).continuousOn
        exact hE_c.mono (Icc_subset_Icc (by simp only [u1]; linarith [hup.1]) (hu2_le_c.trans hgeom.2.2.2.le))
      · intro s hs
        have ⟨g, hg⟩ := hhyp
        have hs_pos : 0 < s := by simp only [u1] at hs; linarith [hup.1, hs.1]
        have hs_lt : s < F.L := lt_of_le_of_lt (hs.2.trans hu2_le_c) hgeom.2.2.2
        have hGpos : 0 < F.G 0 q.1.1 s := lt_of_lt_of_le (hg q.1.1 hq.1.1.1).gstar_pos ((hg q.1.1 hq.1.1.1).G0_lb s ⟨hs_pos.le, hs_lt.le⟩)
        have hEpos : 0 < E0 F.L (F.G 0 q.1.1) s := by
          unfold E0
          have : 0 < F.L - s := by linarith
          positivity
        positivity
    have harc_bounds : ∀ s ∈ Icc u1 u2,
        0 < Real.arccos ((q.1.2 - F.B 0 q.1.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s))) ∧
        Real.arccos ((q.1.2 - F.B 0 q.1.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s))) < Real.pi := by
      intro s hs
      have hTs := hT_pos_seg s hs
      unfold Tfun at hTs
      have ⟨g, hg⟩ := hhyp
      have hs_pos : 0 < s := by simp only [u1] at hs; linarith [hup.1, hs.1]
      have hs_lt : s < F.L := lt_of_le_of_lt (hs.2.trans hu2_le_c) hgeom.2.2.2
      have hGpos : 0 < F.G 0 q.1.1 s := lt_of_lt_of_le (hg q.1.1 hq.1.1.1).gstar_pos ((hg q.1.1 hq.1.1.1).G0_lb s ⟨hs_pos.le, hs_lt.le⟩)
      have hEpos : 0 < E0 F.L (F.G 0 q.1.1) s := by
        unfold E0
        have : 0 < F.L - s := by linarith
        positivity
      have hsq : (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s)) ^ 2 = 4 * E0 F.L (F.G 0 q.1.1) s := by
        rw [mul_pow, Real.sq_sqrt hEpos.le]; ring
      have h2sq_pos : 0 < 2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s) := by positivity
      have habs : |(q.1.2 - F.B 0 q.1.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s))| < 1 := by
        rw [abs_div, abs_of_pos h2sq_pos, div_lt_one h2sq_pos]
        have h1 : |q.1.2 - F.B 0 q.1.1 s| ^ 2 < (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s)) ^ 2 := by
          rw [sq_abs, hsq]; linarith only [hTs]
        nlinarith only [h1, abs_nonneg (q.1.2 - F.B 0 q.1.1 s), Real.sqrt_nonneg (E0 F.L (F.G 0 q.1.1) s)]
      have ⟨hgt, hlt⟩ := abs_lt.mp habs
      exact ⟨Real.arccos_pos.mpr hlt, Real.arccos_lt_pi.mpr hgt⟩
    have hint_all : ∀ {a' b' : ℝ}, 0 ≤ a' → a' ≤ b' → b' ≤ c_ext →
        IntervalIntegrable
          (fun s => Real.arccos ((q.1.2 - F.B 0 q.1.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s)))) volume a' b' := by
      intro a' b' ha' hab' hb'
      have hcont : ContinuousOn
          (fun s => Real.arccos ((q.1.2 - F.B 0 q.1.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s)))) (Ioc a' b') := by
        refine Real.continuous_arccos.comp_continuousOn ?_
        refine (continuousOn_const.sub ((hreg.2.1 q.1.1 hq.1.1.1).continuousOn.mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha' (hb'.trans hcext_lt.le))))).div ?_ ?_
        · refine continuousOn_const.mul (ContinuousOn.sqrt ?_)
          have hE_c : ContinuousOn (E0 F.L (F.G 0 q.1.1)) (Icc 0 F.L) := by
            unfold E0; exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (hreg.1.1 q.1.1 hq.1.1.1).continuousOn
          exact hE_c.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha' (hb'.trans hcext_lt.le)))
        · intro s hs
          have ⟨g, hg⟩ := hhyp
          have hs_pos : 0 < s := lt_of_le_of_lt ha' hs.1
          have hs_lt : s < F.L := lt_of_le_of_lt (hs.2.trans hb') hcext_lt
          have hGpos : 0 < F.G 0 q.1.1 s := lt_of_lt_of_le (hg q.1.1 hq.1.1.1).gstar_pos ((hg q.1.1 hq.1.1.1).G0_lb s ⟨hs_pos.le, hs_lt.le⟩)
          have hEpos : 0 < E0 F.L (F.G 0 q.1.1) s := by
            unfold E0
            have : 0 < F.L - s := by linarith
            positivity
          positivity
      exact ⟨IntegrableOn.of_bound (isCompact_Icc.measure_lt_top.trans_le' (measure_mono Ioc_subset_Icc_self))
        (hcont.aestronglyMeasurable measurableSet_Ioc) Real.pi (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi _),
        by rw [Ioc_eq_empty_of_le hab']; exact integrableOn_empty⟩
    have hu1_nn : 0 ≤ u1 := by simp only [u1]; linarith [hup.1]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all le_rfl hu1_nn (hu1_lt.le.trans (hu2_le.trans hq.1.2.2)))
      (hint_all hu1_nn hu1_lt.le (hu2_le.trans hq.1.2.2))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all le_rfl (hu1_nn.trans hu1_lt.le) (hu2_le.trans hq.1.2.2))
      (hint_all (hu1_nn.trans hu1_lt.le) hu2_le hq.1.2.2)
    have hseg_pos : 0 < ∫ s in u1..u2,
        Real.arccos ((q.1.2 - F.B 0 q.1.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s))) :=
      intervalIntegral.integral_pos hu1_lt hcont_seg (fun s hs => (harc_bounds s (Ioc_subset_Icc_self hs)).1.le)
        ⟨u1, left_mem_Icc.mpr hu1_lt.le, (harc_bounds u1 (left_mem_Icc.mpr hu1_lt.le)).1⟩
    have hseg_lt : (∫ s in u1..u2,
        Real.arccos ((q.1.2 - F.B 0 q.1.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s)))) < Real.pi * (u2 - u1) := by
      have hpos_sub : 0 < ∫ s in u1..u2,
          (Real.pi - Real.arccos ((q.1.2 - F.B 0 q.1.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s)))) :=
        intervalIntegral.integral_pos hu1_lt (continuousOn_const.sub hcont_seg)
          (fun s hs => sub_nonneg.mpr (harc_bounds s (Ioc_subset_Icc_self hs)).2.le)
          ⟨u1, left_mem_Icc.mpr hu1_lt.le, sub_pos.mpr (harc_bounds u1 (left_mem_Icc.mpr hu1_lt.le)).2⟩
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont_seg.intervalIntegrable_of_Icc hu1_lt.le),
        intervalIntegral.integral_const, smul_eq_mul] at hpos_sub
      linarith only [hpos_sub]
    have hleft_nn : 0 ≤ ∫ s in (0 : ℝ)..u1,
        Real.arccos ((q.1.2 - F.B 0 q.1.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s))) :=
      intervalIntegral.integral_nonneg hu1_nn fun _ _ => Real.arccos_nonneg _
    have hright_nn : 0 ≤ ∫ s in u2..q.2,
        Real.arccos ((q.1.2 - F.B 0 q.1.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s))) :=
      intervalIntegral.integral_nonneg hu2_le fun _ _ => Real.arccos_nonneg _
    have hleft_le : (∫ s in (0 : ℝ)..u1,
        Real.arccos ((q.1.2 - F.B 0 q.1.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s)))) ≤ Real.pi * u1 := by
      have h1 := intervalIntegral.integral_mono_on hu1_nn
        (hint_all le_rfl hu1_nn (hu1_lt.le.trans (hu2_le.trans hq.1.2.2))) intervalIntegrable_const
        (fun s _ => Real.arccos_le_pi _)
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using h1
    have hright_le : (∫ s in u2..q.2,
        Real.arccos ((q.1.2 - F.B 0 q.1.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s)))) ≤ Real.pi * (q.2 - u2) := by
      have h1 := intervalIntegral.integral_mono_on hu2_le
        (hint_all (hu1_nn.trans hu1_lt.le) hu2_le hq.1.2.2) intervalIntegrable_const
        (fun s _ => Real.arccos_le_pi _)
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
    refine ⟨hq2_pos, ?_, ?_⟩
    · unfold thetaL; linarith only [hsplit1, hsplit2, hleft_nn, hseg_pos, hright_nn]
    · unfold thetaL; linarith only [hsplit1, hsplit2, hleft_le, hseg_lt, hright_le]
  classical
  let Y_ext : Par × ℝ → ℝ → ℝ := fun p u =>
    if h : (p, u) ∈ S_ext then
      (existsUnique_Omod_eq (hth_strict (p, u) h).1.le (hth_strict (p, u) h).2.1.le (hth_strict (p, u) h).2.2.le).choose
    else 0
  have hYext_spec : ∀ q ∈ S_ext,
      |Y_ext q.1 q.2| < 2 * Real.sqrt q.2 ∧
      Omod q.2 (Y_ext q.1 q.2) = thetaL F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2 q.2 := by
    intro q hq
    have hs := hth_strict q hq
    have heq : Y_ext q.1 q.2 = (existsUnique_Omod_eq hs.1.le hs.2.1.le hs.2.2.le).choose := by
      simp only [Y_ext, hq, ↓reduceDIte]
    rw [heq]
    have hsp := (existsUnique_Omod_eq hs.1.le hs.2.1.le hs.2.2.le).choose_spec.1
    refine ⟨abs_lt.mpr ⟨lt_of_le_of_ne hsp.1.1 ?_, lt_of_le_of_ne hsp.1.2 ?_⟩, hsp.2⟩
    · intro hlo
      have htop := Omod_bot hs.1.le
      rw [← hlo] at hsp
      linarith [hsp.2, htop, hs.2.2]
    · intro hhi
      have hbot := Omod_top q.2
      rw [hhi] at hsp
      linarith [hsp.2, hbot, hs.2.1]
  have hYext_eq_Y : ∀ q ∈ S_osc, Y_ext q.1 q.2 = bulkWeberY F q.1.1 q.1.2 q.2 := by
    intro q hq
    have hsp := hYext_spec q (hS_sub hq)
    have hle : F.uMinus q.1.1 q.1.2 ≤ q.2 := by linarith [hq.2]
    have hYO := bulkWeberY_matchO hhyp hreg hband hgeom hoverlap hq.1.1.1 hq.1.1.2 ⟨hle, hq.1.2.2⟩
    have htb := thetaL_bounds hhyp hreg hband hgeom hoverlap hq.1.1.1 hq.1.1.2 hq.1.2
    have hY_mem : bulkWeberY F q.1.1 q.1.2 q.2 ∈ Icc (-(2 * Real.sqrt q.2)) (2 * Real.sqrt q.2) := by
      unfold bulkWeberY
      have hnot : ¬q.2 < F.uMinus q.1.1 q.1.2 := not_lt.mpr hle
      simp only [hnot, hq.1.2.1, htb.1, htb.2.1, and_self, ↓reduceDIte]
      exact (existsUnique_Omod_eq hq.1.2.1 htb.1 htb.2.1).choose_spec.1.1
    exact (existsUnique_Omod_eq hq.1.2.1 htb.1 htb.2.1).unique
      ⟨abs_le.mp hsp.1.le, hsp.2⟩ ⟨hY_mem, hYO⟩
  -- Step 5: Joint continuity of `Y_ext` on `S_ext` via compact cluster-point uniqueness!
  have hYext_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => Y_ext q.1 q.2) S_ext := by
    intro q0 hq0
    let M_Y : ℝ := 2 * Real.sqrt c_ext
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
      (eventually_nhdsWithin_of_forall fun q hq => by
        have h1 := (hYext_spec q hq).1.le
        have h2 : 2 * Real.sqrt q.2 ≤ M_Y := by simp only [M_Y]; gcongr; exact hq.1.2.2
        exact abs_le.mp (h1.trans h2)) fun y _ hy => ?_
    let l : Filter ((Par × ℝ) × ℝ) := 𝓝[S_ext] q0 ⊓ Filter.comap (fun q => Y_ext q.1 q.2) (𝓝 y)
    have hl_ne : l.NeBot := by
      have hmap : (Filter.map (fun q : (Par × ℝ) × ℝ => Y_ext q.1 q.2) l).NeBot := by
        dsimp only [l]; rw [inf_comm, Filter.push_pull']; exact hy
      exact hmap.of_map
    have hl_q : Tendsto id l (𝓝[S_ext] q0) := tendsto_id.mono_left inf_le_left
    have hl_y : Tendsto (fun q => Y_ext q.1 q.2) l (𝓝 y) := tendsto_comap.mono_left inf_le_right
    have hl_S : ∀ᶠ q in l, q ∈ S_ext := Filter.mem_inf_of_left self_mem_nhdsWithin
    have hu_lim : Tendsto (fun q : (Par × ℝ) × ℝ => q.2) l (𝓝 q0.2) :=
      continuous_snd.continuousAt.tendsto.comp (hl_q.mono_right nhdsWithin_le_nhds)
    have hsq_lim : Tendsto (fun q : (Par × ℝ) × ℝ => 2 * Real.sqrt q.2) l (𝓝 (2 * Real.sqrt q0.2)) :=
      (continuous_const.mul Real.continuous_sqrt).continuousAt.tendsto.comp hu_lim
    have hy_mem : y ∈ Icc (-(2 * Real.sqrt q0.2)) (2 * Real.sqrt q0.2) := by
      refine ⟨le_of_tendsto_of_tendsto hsq_lim.neg hl_y ?_, le_of_tendsto_of_tendsto hl_y hsq_lim ?_⟩
      · filter_upwards [hl_S] with q hq; exact (abs_le.mp (hYext_spec q hq).1.le).1
      · filter_upwards [hl_S] with q hq; exact (abs_le.mp (hYext_spec q hq).1.le).2
    have hth_lim : Tendsto (fun q : (Par × ℝ) × ℝ => thetaL F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2 q.2) l
        (𝓝 (thetaL F.L (F.G 0 q0.1.1) (F.B 0 q0.1.1) q0.1.2 q0.2)) :=
      ((hth_c_ext.mono (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ S_ext) => hq.1)) q0 hq0).tendsto.comp hl_q
    have hq0_pos := (hth_strict q0 hq0).1
    have hO_form_lim : Tendsto (fun q : (Par × ℝ) × ℝ =>
        q.2 * (Real.arccos (Y_ext q.1 q.2 / (2 * Real.sqrt q.2)) -
          (Y_ext q.1 q.2 / (2 * Real.sqrt q.2)) * Real.sqrt (1 - (Y_ext q.1 q.2 / (2 * Real.sqrt q.2)) ^ 2))) l
        (𝓝 (q0.2 * (Real.arccos (y / (2 * Real.sqrt q0.2)) -
          (y / (2 * Real.sqrt q0.2)) * Real.sqrt (1 - (y / (2 * Real.sqrt q0.2)) ^ 2)))) := by
      have hrat_lim : Tendsto (fun q : (Par × ℝ) × ℝ => Y_ext q.1 q.2 / (2 * Real.sqrt q.2)) l
          (𝓝 (y / (2 * Real.sqrt q0.2))) :=
        hl_y.div hsq_lim (by positivity)
      exact hu_lim.mul ((Real.continuous_arccos.continuousAt.tendsto.comp hrat_lim).sub
        (hrat_lim.mul (Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub (hrat_lim.pow 2)))))
    have hO_eq_th : Omod q0.2 y = thetaL F.L (F.G 0 q0.1.1) (F.B 0 q0.1.1) q0.1.2 q0.2 := by
      rw [Omod_eq_arccos hq0_pos (abs_le.mpr hy_mem)]
      refine tendsto_nhds_unique hO_form_lim (hth_lim.congr' ?_)
      filter_upwards [hl_S] with q hq
      rw [← (hYext_spec q hq).2, Omod_eq_arccos (hth_strict q hq).1 (hYext_spec q hq).1.le]
    have h0sp := hYext_spec q0 hq0
    have h0st := hth_strict q0 hq0
    exact (existsUnique_Omod_eq h0st.1.le h0st.2.1.le h0st.2.2.le).unique
      ⟨hy_mem, hO_eq_th⟩ ⟨abs_le.mp h0sp.1.le, h0sp.2⟩
  -- Step 6: Uniform lower bound `cH2` on `S_osc` and uniform `C^3` bounds on `Y_ext` at `S_osc`!
  have hS_osc_comp : IsCompact S_osc := by
    have hDom : IsCompact (P ×ˢ Icc 0 (c + σ)) := hP_comp.prod isCompact_Icc
    have : CompactSpace ↑(P ×ˢ Icc 0 (c + σ)) := isCompact_iff_compactSpace.mp hDom
    have hcl : IsClosed {q : ↑(P ×ˢ Icc 0 (c + σ)) | F.uMinus q.1.1.1 q.1.1.2 + x0 / 2 ≤ q.1.2} :=
      isClosed_le (((hum_c.comp continuous_fst.continuousOn
        (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ P ×ˢ Icc 0 (c + σ)) => hq.1)).add continuousOn_const).domRestrict)
        (continuous_snd.comp continuous_subtype_val)
    have heq : S_osc = Subtype.val '' {q : ↑(P ×ˢ Icc 0 (c + σ)) | F.uMinus q.1.1.1 q.1.1.2 + x0 / 2 ≤ q.1.2} := by
      ext q; simp only [S_osc, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
      tauto
    rw [heq]; exact hcl.isCompact.image continuous_subtype_val
  rcases S_osc.eq_empty_or_nonempty with hS_emp | hS_ne
  · exact ⟨1, 0, one_pos, le_rfl, by rw [hS_emp]; exact continuousOn_empty _,
      fun q hq => False.elim (by rw [hS_emp] at hq; exact hq),
      fun q hq => False.elim (by rw [hS_emp] at hq; exact hq)⟩
  -- Continuity of `bulkWeberY` on `S_osc`
  have hY_c_osc : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkWeberY F q.1.1 q.1.2 q.2) S_osc :=
    (hYext_c.mono hS_sub).congr fun q hq => (hYext_eq_Y q hq).symm
  -- Uniform lower bound `cH2 > 0` on `(4 * u - Y^2) / (u - u_-)` over compact `S_osc`
  have hHz_c : ContinuousOn (fun q : (Par × ℝ) × ℝ =>
      (4 * q.2 - bulkWeberY F q.1.1 q.1.2 q.2 ^ 2) / (q.2 - F.uMinus q.1.1 q.1.2)) S_osc := by
    refine ((continuousOn_const.mul continuousOn_snd).sub (hY_c_osc.pow 2)).div
      (continuousOn_snd.sub (hum_c.comp continuousOn_fst (fun q hq => hq.1.1))) ?_
    intro q hq; exact (by linarith [hq.2] : 0 < q.2 - F.uMinus q.1.1 q.1.2).ne'
  obtain ⟨qH, hqH, hmin_H⟩ := hS_osc_comp.exists_isMinOn hS_ne hHz_c
  let cH2 : ℝ := (4 * qH.2 - bulkWeberY F qH.1.1 qH.1.2 qH.2 ^ 2) / (qH.2 - F.uMinus qH.1.1 qH.1.2)
  have hcH2_pos : 0 < cH2 := by
    have hsp := hYext_spec qH (hS_sub hqH)
    rw [hYext_eq_Y qH hqH] at hsp
    have hsq : (2 * Real.sqrt qH.2) ^ 2 = 4 * qH.2 := by
      rw [mul_pow, Real.sq_sqrt (hth_strict qH (hS_sub hqH)).1.le]; ring
    have h4 : 0 < 4 * qH.2 - bulkWeberY F qH.1.1 qH.1.2 qH.2 ^ 2 := by
      have h1 : |bulkWeberY F qH.1.1 qH.1.2 qH.2| ^ 2 < (2 * Real.sqrt qH.2) ^ 2 := by
        nlinarith only [hsp.1, abs_nonneg (bulkWeberY F qH.1.1 qH.1.2 qH.2), Real.sqrt_nonneg qH.2]
      rw [sq_abs, hsq] at h1; linarith
    have hden : 0 < qH.2 - F.uMinus qH.1.1 qH.1.2 := by linarith [hqH.2]
    exact div_pos h4 hden
  have hcH2_lb : ∀ q ∈ S_osc, cH2 ≤ (4 * q.2 - bulkWeberY F q.1.1 q.1.2 q.2 ^ 2) / (q.2 - F.uMinus q.1.1 q.1.2) :=
    fun q hq => isMinOn_iff.mp hmin_H q hq
  -- Uniform `C^3` bounds via `implicit_deriv_bounds_three` on `Omod u (Y_ext p u) = thetaL p u`!
  -- Compact image `K_O := (fun q => (q.2, Y_ext q.1 q.2)) '' S_osc ⊆ { p | 0 < p.1 ∧ |p.2| < 2 √p.1 }`
  let U_O : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ |p.2| < 2 * Real.sqrt p.1}
  have hUO_open : IsOpen U_O :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ => |p.2|)
        (by fun_prop : Continuous fun p : ℝ × ℝ => 2 * Real.sqrt p.1))
  let K_O : Set (ℝ × ℝ) := (fun q : (Par × ℝ) × ℝ => (q.2, Y_ext q.1 q.2)) '' S_osc
  have hKO_comp : IsCompact K_O := hS_osc_comp.image_of_continuousOn (continuousOn_snd.prodMk (hYext_c.mono hS_sub))
  have hKO_sub : K_O ⊆ U_O := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(hth_strict q (hS_sub hq)).1, (hYext_spec q (hS_sub hq)).1⟩
  obtain ⟨M_O, hMO_nn, hMO_bd⟩ := exists_uniform_iteratedFDeriv_bound_2d hUO_open hKO_comp hKO_sub Omod_contDiffOn3
  -- Uniform lower bound `c_O > 0` on `|deriv (Omod u) (Y_ext p u)| = (1/2) √(4 u - Y^2)` on `S_osc`
  have h4_lb : ∀ q ∈ S_osc, cH2 * (x0 / 2) ≤ 4 * q.2 - Y_ext q.1 q.2 ^ 2 := by
    intro q hq
    rw [hYext_eq_Y q hq]
    have h1 := hcH2_lb q hq
    have hden : 0 < q.2 - F.uMinus q.1.1 q.1.2 := by linarith [hq.2]
    rw [le_div_iff₀ hden] at h1
    nlinarith only [h1, hq.2, hcH2_pos]
  let c_O : ℝ := (1 / 2) * Real.sqrt (cH2 * (x0 / 2))
  have hcO_pos : 0 < c_O := by positivity
  -- Uniform `C^3` bounds on `thetaL` (i.e. `C^2` bounds on `u ↦ Real.arccos (bulkQRaw u / (2 √u))`) at `S_osc`!
  -- Get `C^4` regularity and bounds of `bulkQExt` on `Icc (-c_ext/16) c_ext` via `bulkQExt_reg` with `σ' := σ + εR`!
  have ⟨_, hExt_cd_e, hExt_c_e⟩ := bulkQExt_reg (Jlo := Jlo) (Jhi := Jhi) hhyp hreg hgeom_ext
  rw [hcext_eq] at hExt_cd_e hExt_c_e
  -- Compact image `K_arc := (fun q => (q.2, bulkQRaw F q.1.1 q.1.2 q.2)) '' S_osc ⊆ { p | 0 < p.1 ∧ p.2^2 < 4 * p.1 }`
  let U_arc : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < 4 * p.1}
  have hUarc_open : IsOpen U_arc :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 ^ 2)
        (by fun_prop : Continuous fun p : ℝ × ℝ => 4 * p.1))
  have hqraw_c_osc : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkQExt F q.1.1 q.1.2 q.2) S_osc := by
    have h0 := hExt_c_e 0 (Nat.zero_le 4)
    have hsub : S_osc ⊆ P ×ˢ Icc (-(c_ext / 16)) c_ext := fun q hq =>
      ⟨hq.1.1, by linarith [hq.1.2.1, hcext_pos], by simp only [c_ext]; linarith [hq.1.2.2]⟩
    refine (h0.mono hsub).congr fun q _ => ?_
    simp [iteratedDerivWithin_zero]
  let K_arc : Set (ℝ × ℝ) := (fun q : (Par × ℝ) × ℝ => (q.2, bulkQExt F q.1.1 q.1.2 q.2)) '' S_osc
  have hKarc_comp : IsCompact K_arc := hS_osc_comp.image_of_continuousOn (continuousOn_snd.prodMk hqraw_c_osc)
  have hKarc_sub : K_arc ⊆ U_arc := by
    rintro _ ⟨q, hq, rfl⟩
    have hq2_pos := (hth_strict q (hS_sub hq)).1
    have hTs := hT_pos_ext q.1 hq.1.1 q.2 ⟨by linarith [hq.2], by linarith [hq.1.2.2, hεR_pos]⟩
    have hext : bulkQExt F q.1.1 q.1.2 q.2 = bulkQRaw F q.1.1 q.1.2 q.2 :=
      hestenes4_of_nonneg (bulkQRaw F q.1.1 q.1.2) hq.1.2.1
    refine ⟨hq2_pos, ?_⟩
    dsimp only
    rw [hext]
    have ⟨g, hg⟩ := hhyp
    have hGpos : 0 < F.G 0 q.1.1 q.2 := lt_of_lt_of_le (hg q.1.1 hq.1.1.1).gstar_pos
      ((hg q.1.1 hq.1.1.1).G0_lb q.2 ⟨hq.1.2.1, hq.1.2.2.trans hgeom.2.2.2.le⟩)
    have hLpos : 0 < F.L - q.2 := by linarith [hq.1.2.2, hgeom.2.2.2]
    have hfac := four_mul_sub_bulkQRaw_sq (F := F) (μ := q.1.1) (X := q.1.2) (u := q.2) (mul_pos hLpos hGpos)
    have h4 : 0 < 4 * q.2 - bulkQRaw F q.1.1 q.1.2 q.2 ^ 2 := by
      rw [hfac]; exact div_pos hTs (mul_pos hLpos hGpos)
    linarith
  obtain ⟨M_arc, hMarc_nn, hMarc_bd⟩ := exists_uniform_iteratedFDeriv_bound_2d hUarc_open hKarc_comp hKarc_sub
    arccos_div_two_sqrt_contDiffOn3
  -- Uniform bound `M_q` on `|iteratedDerivWithin k (bulkQExt) (Icc (-(c_ext/16)) c_ext) u|` for `k ∈ {1, 2, 3}` on `S_osc`
  have hMq_ex : ∃ M_q : ℝ, 0 ≤ M_q ∧ ∀ k ∈ ({1, 2, 3} : Finset ℕ), ∀ q ∈ S_osc,
      |iteratedDerivWithin k (bulkQExt F q.1.1 q.1.2) (Icc (-(c_ext / 16)) c_ext) q.2| ≤ M_q := by
    have hsub : S_osc ⊆ P ×ˢ Icc (-(c_ext / 16)) c_ext := fun q hq =>
      ⟨hq.1.1, by linarith [hq.1.2.1, hcext_pos], by simp only [c_ext]; linarith [hq.1.2.2]⟩
    have hk : ∀ k ≤ 3, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ q ∈ S_osc,
        |iteratedDerivWithin k (bulkQExt F q.1.1 q.1.2) (Icc (-(c_ext / 16)) c_ext) q.2| ≤ Ck := by
      intro k hk
      obtain ⟨q0, _, hmax⟩ := hS_osc_comp.exists_isMaxOn hS_ne ((hExt_c_e k (by omega)).mono hsub).abs
      exact ⟨|iteratedDerivWithin k (bulkQExt F q0.1.1 q0.1.2) (Icc (-(c_ext / 16)) c_ext) q0.2|,
        abs_nonneg _, fun q hq => isMaxOn_iff.mp hmax q hq⟩
    obtain ⟨C1, hC1, hb1⟩ := hk 1 (by omega)
    obtain ⟨C2, _, hb2⟩ := hk 2 (by omega)
    obtain ⟨C3, _, hb3⟩ := hk 3 (by omega)
    refine ⟨max C1 (max C2 C3), le_trans hC1 (le_max_left _ _), fun k hk q hq => ?_⟩
    fin_cases hk
    · exact (hb1 q hq).trans (le_max_left _ _)
    · exact (hb2 q hq).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact (hb3 q hq).trans (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨M_q, hMq_nn, hMq_bd⟩ := hMq_ex
  let M_R : ℝ := max Real.pi (max (M_arc * (1 + M_q)) (M_arc * (1 + M_q) ^ 2 + M_arc * M_q))
  have hMR_nn : 0 ≤ M_R := le_trans Real.pi_pos.le (le_max_left _ _)
  let B0 : ℝ := 2 * Real.sqrt (c + σ)
  let B1 : ℝ := (M_R + M_O) / c_O
  have hB1_nn : 0 ≤ B1 := by positivity
  let B2 : ℝ := (M_R + M_O * (1 + B1) ^ 2) / c_O
  let B3 : ℝ := (M_R + M_O * (1 + B1) ^ 3 + 3 * M_O * (1 + B1) * B2) / c_O
  let M_osc : ℝ := max (max B0 B1) (max B2 B3)
  have hMosc_nn : 0 ≤ M_osc := le_trans (by positivity : 0 ≤ B0) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨cH2, M_osc, hcH2_pos, hMosc_nn, hY_c_osc, hcH2_lb, fun q hq => ?_⟩
  -- For each `q = (p, u) ∈ S_osc`, `Y_ext q.1` is `C^3` at `q.2` with derivative bounds `≤ M_osc`!
  refine ⟨Y_ext q.1, ?_, ?_⟩
  · -- `bulkWeberY q.1.1 q.1.2 =ᶠ[𝓝[Icc 0 (c + σ)] q.2] Y_ext q.1`
    have hopen : IsOpen {v : ℝ | F.uMinus q.1.1 q.1.2 + x0 / 3 < v} := isOpen_lt continuous_const continuous_id
    have hmem : q.2 ∈ {v : ℝ | F.uMinus q.1.1 q.1.2 + x0 / 3 < v} := show F.uMinus q.1.1 q.1.2 + x0 / 3 < q.2 by
      linarith [hq.2]
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with v hv hvI
    have hv_ext : (q.1, v) ∈ S_ext := ⟨⟨hq.1.1, hvI.1, by simp only [c_ext]; linarith [hvI.2]⟩, hv.le⟩
    have hv_le : F.uMinus q.1.1 q.1.2 ≤ v := by linarith [hv]
    have hsp := hYext_spec (q.1, v) hv_ext
    have hYO := bulkWeberY_matchO hhyp hreg hband hgeom hoverlap hq.1.1.1 hq.1.1.2 ⟨hv_le, hvI.2⟩
    have htb := thetaL_bounds hhyp hreg hband hgeom hoverlap hq.1.1.1 hq.1.1.2 hvI
    have hY_mem : bulkWeberY F q.1.1 q.1.2 v ∈ Icc (-(2 * Real.sqrt v)) (2 * Real.sqrt v) := by
      unfold bulkWeberY
      have hnot : ¬v < F.uMinus q.1.1 q.1.2 := not_lt.mpr hv_le
      simp only [hnot, hvI.1, htb.1, htb.2.1, and_self, ↓reduceDIte]
      exact (existsUnique_Omod_eq hvI.1 htb.1 htb.2.1).choose_spec.1.1
    exact (existsUnique_Omod_eq hvI.1 htb.1 htb.2.1).unique ⟨hY_mem, hYO⟩ ⟨abs_le.mp hsp.1.le, hsp.2⟩
  · -- Apply `implicit_deriv_bounds_three` to `Omod s (Y_ext q.1 s) = thetaL ... s` at `q.2`!
    let I_open : Set ℝ := Ioo (F.uMinus q.1.1 q.1.2 + x0 / 3) c_ext
    have hq2_I : q.2 ∈ I_open := ⟨by linarith [hq.2], by simp only [c_ext]; linarith [hq.1.2.2]⟩
    have hI_sub_ext : ∀ s ∈ I_open, (q.1, s) ∈ S_ext := fun s hs =>
      ⟨⟨hq.1.1, by linarith [hs.1, (bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hq.1.1.1 hq.1.1.2).1], hs.2.le⟩, hs.1.le⟩
    have hO_cd : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => Omod p.1 p.2) (q.2, Y_ext q.1 q.2) :=
      Omod_contDiffOn3.contDiffAt (hUO_open.mem_nhds (hKO_sub ⟨q, hq, rfl⟩))
    have hY_contAt : ContinuousAt (Y_ext q.1) q.2 :=
      (hYext_c.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => hI_sub_ext s hs)).continuousAt
        (isOpen_Ioo.mem_nhds hq2_I)
    have hsol_ev : ∀ᶠ s in 𝓝 q.2, Omod s (Y_ext q.1 s) = thetaL F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2 s := by
      filter_upwards [isOpen_Ioo.mem_nhds hq2_I] with s hs
      exact (hYext_spec (q.1, s) (hI_sub_ext s hs)).2
    have hLy_lb : c_O ≤ |deriv (fun w => Omod q.2 w) (Y_ext q.1 q.2)| := by
      have hsp := hYext_spec q (hS_sub hq)
      have hd := hasDerivAt_Omod_z (hth_strict q (hS_sub hq)).1 hsp.1
      rw [hd.deriv, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
      have hge := h4_lb q hq
      simp only [c_O]; gcongr
    -- Regularity and `C^3` derivative bounds of `thetaL` at `q.2`:
    -- On `I_open`, `deriv (thetaL) s = Real.arccos (bulkQExt s / (2 √s))`!
    have hq_cd_I : ContDiffOn ℝ 4 (bulkQExt F q.1.1 q.1.2) I_open :=
      (hExt_cd_e q.1.1 hq.1.1.1 q.1.2 hq.1.1.2).mono fun s hs =>
        ⟨by linarith [hs.1, (bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hq.1.1.1 hq.1.1.2).1, hcext_pos], hs.2.le⟩
    let g_arc : ℝ → ℝ := fun s => Real.arccos (bulkQExt F q.1.1 q.1.2 s / (2 * Real.sqrt s))
    have hth_deriv : ∀ s ∈ I_open, HasDerivAt (thetaL F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2) (g_arc s) s := by
      intro s hs
      have hs_pos : 0 < s := (hth_strict (q.1, s) (hI_sub_ext s hs)).1
      have hs_lt : s < F.L := lt_of_lt_of_le hs.2 hcext_lt.le
      have hcont_on : ContinuousOn
          (fun v => Real.arccos ((q.1.2 - F.B 0 q.1.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) v)))) I_open := by
        refine Real.continuous_arccos.comp_continuousOn ?_
        refine (continuousOn_const.sub ((hreg.2.1 q.1.1 hq.1.1.1).continuousOn.mono
          (fun v hv => ⟨(hth_strict (q.1, v) (hI_sub_ext v hv)).1.le, hv.2.le.trans hcext_lt.le⟩))).div ?_ ?_
        · refine continuousOn_const.mul (ContinuousOn.sqrt ?_)
          have hE_c : ContinuousOn (E0 F.L (F.G 0 q.1.1)) (Icc 0 F.L) := by
            unfold E0; exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (hreg.1.1 q.1.1 hq.1.1.1).continuousOn
          exact hE_c.mono (fun v hv => ⟨(hth_strict (q.1, v) (hI_sub_ext v hv)).1.le, hv.2.le.trans hcext_lt.le⟩)
        · intro v hv
          have ⟨g, hg⟩ := hhyp
          have hv_pos := (hth_strict (q.1, v) (hI_sub_ext v hv)).1
          have hv_lt : v < F.L := lt_of_lt_of_le hv.2 hcext_lt.le
          have hGpos : 0 < F.G 0 q.1.1 v := lt_of_lt_of_le (hg q.1.1 hq.1.1.1).gstar_pos ((hg q.1.1 hq.1.1.1).G0_lb v ⟨hv_pos.le, hv_lt.le⟩)
          have hEpos : 0 < E0 F.L (F.G 0 q.1.1) v := by
            unfold E0
            have : 0 < F.L - v := by linarith
            positivity
          positivity
      have hcont_at : ContinuousAt
          (fun v => Real.arccos ((q.1.2 - F.B 0 q.1.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) v)))) s :=
        hcont_on.continuousAt (isOpen_Ioo.mem_nhds hs)
      have hint_s : IntervalIntegrable
          (fun w => Real.arccos ((q.1.2 - F.B 0 q.1.1 w) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) w)))) volume 0 s := by
        have hcont : ContinuousOn
            (fun w => Real.arccos ((q.1.2 - F.B 0 q.1.1 w) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) w)))) (Ioc 0 s) := by
          refine Real.continuous_arccos.comp_continuousOn ?_
          refine (continuousOn_const.sub ((hreg.2.1 q.1.1 hq.1.1.1).continuousOn.mono
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs_lt.le)))).div ?_ ?_
          · refine continuousOn_const.mul (ContinuousOn.sqrt ?_)
            have hE_c : ContinuousOn (E0 F.L (F.G 0 q.1.1)) (Icc 0 F.L) := by
              unfold E0; exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (hreg.1.1 q.1.1 hq.1.1.1).continuousOn
            exact hE_c.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs_lt.le))
          · intro w hw
            have ⟨g, hg⟩ := hhyp
            have hw_pos : 0 < w := hw.1
            have hw_lt : w < F.L := lt_of_le_of_lt hw.2 hs_lt
            have hGpos : 0 < F.G 0 q.1.1 w := lt_of_lt_of_le (hg q.1.1 hq.1.1.1).gstar_pos ((hg q.1.1 hq.1.1.1).G0_lb w ⟨hw_pos.le, hw_lt.le⟩)
            have hEpos : 0 < E0 F.L (F.G 0 q.1.1) w := by
              unfold E0
              have : 0 < F.L - w := by linarith
              positivity
            positivity
        exact ⟨IntegrableOn.of_bound (isCompact_Icc.measure_lt_top.trans_le' (measure_mono Ioc_subset_Icc_self))
          (hcont.aestronglyMeasurable measurableSet_Ioc) Real.pi (Filter.Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi _),
          by rw [Ioc_eq_empty_of_le hs_pos.le]; exact integrableOn_empty⟩
      have hd := intervalIntegral.integral_hasDerivAt_right hint_s
        (hcont_on.stronglyMeasurableAtFilter isOpen_Ioo s hs) hcont_at
      have ⟨g, hg⟩ := hhyp
      have hGpos : 0 < F.G 0 q.1.1 s := lt_of_lt_of_le (hg q.1.1 hq.1.1.1).gstar_pos
        ((hg q.1.1 hq.1.1.1).G0_lb s ⟨hs_pos.le, hs_lt.le⟩)
      have heq : Real.arccos ((q.1.2 - F.B 0 q.1.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) s))) = g_arc s := by
        simp only [g_arc]; unfold bulkQExt
        rw [hestenes4_of_nonneg (bulkQRaw F q.1.1 q.1.2) hs_pos.le,
          bulkQRaw_div_two_sqrt hs_pos (mul_pos (by linarith) hGpos)]
      rwa [heq] at hd
    have hgarc_cd : ContDiffOn ℝ 3 g_arc I_open := by
      change ContDiffOn ℝ 3 ((fun p : ℝ × ℝ => Real.arccos (p.2 / (2 * Real.sqrt p.1))) ∘
        fun s => (s, bulkQExt F q.1.1 q.1.2 s)) I_open
      refine arccos_div_two_sqrt_contDiffOn3.comp (contDiffOn_id.prodMk (hq_cd_I.of_le (by decide))) ?_
      intro s hs
      have hs_pos := (hth_strict (q.1, s) (hI_sub_ext s hs)).1
      have hTs := hT_pos_ext q.1 hq.1.1 s ⟨hs.1.le, hs.2.le⟩
      have ⟨g, hg⟩ := hhyp
      have hGpos : 0 < F.G 0 q.1.1 s := lt_of_lt_of_le (hg q.1.1 hq.1.1.1).gstar_pos
        ((hg q.1.1 hq.1.1.1).G0_lb s ⟨hs_pos.le, hs.2.le.trans hcext_lt.le⟩)
      have hLpos : 0 < F.L - s := by linarith [hs.2, hcext_lt]
      have h4 : 0 < 4 * s - bulkQRaw F q.1.1 q.1.2 s ^ 2 := by
        rw [four_mul_sub_bulkQRaw_sq (mul_pos hLpos hGpos)]; exact div_pos hTs (mul_pos hLpos hGpos)
      refine ⟨hs_pos, ?_⟩
      dsimp only; unfold bulkQExt
      have hs_pos' : 0 ≤ s := hs_pos.le
      rw [hestenes4_of_nonneg (bulkQRaw F q.1.1 q.1.2) hs_pos']; linarith
    have hth_cd : ContDiffAt ℝ 3 (thetaL F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2) q.2 := by
      have hcd_on : ContDiffOn ℝ 3 (thetaL F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2) I_open := by
        rw [show (3 : WithTop ℕ∞) = (2 : ℕ∞) + 1 by rfl, contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
        refine ⟨fun s hs => (hth_deriv s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
        refine (hgarc_cd.of_le (by decide)).congr fun s hs => ?_
        rw [derivWithin_of_isOpen isOpen_Ioo hs, (hth_deriv s hs).deriv]
      exact hcd_on.contDiffAt (isOpen_Ioo.mem_nhds hq2_I)
    have hth_bd : ∀ k ∈ ({1, 2, 3} : Finset ℕ),
        |iteratedDeriv k (thetaL F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2) q.2| ≤ M_R := by
      have hdev : deriv (thetaL F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2) =ᶠ[𝓝 q.2] g_arc := by
        filter_upwards [isOpen_Ioo.mem_nhds hq2_I] with s hs
        exact (hth_deriv s hs).deriv
      have hq_cd_at : ContDiffAt ℝ 3 (bulkQExt F q.1.1 q.1.2) q.2 :=
        (hq_cd_I.of_le (by decide)).contDiffAt (isOpen_Ioo.mem_nhds hq2_I)
      have hq_bd_at : ∀ j ∈ ({1, 2, 3} : Finset ℕ), |iteratedDeriv j (bulkQExt F q.1.1 q.1.2) q.2| ≤ M_q := by
        intro j hj
        have hq2_ioo : q.2 ∈ Ioo (-(c_ext / 16)) c_ext :=
          ⟨by linarith [hq.1.2.1, hcext_pos], by simp only [c_ext]; linarith [hq.1.2.2]⟩
        have heq_iter : ∀ n : ℕ, ∀ v ∈ Ioo (-(c_ext / 16)) c_ext,
            iteratedDeriv n (bulkQExt F q.1.1 q.1.2) v =
              iteratedDerivWithin n (bulkQExt F q.1.1 q.1.2) (Icc (-(c_ext / 16)) c_ext) v := by
          intro n
          induction n with
          | zero => intro v _; simp [iteratedDeriv_zero, iteratedDerivWithin_zero]
          | succ m ih =>
            intro v hv
            rw [iteratedDeriv_succ, iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Icc_mem_nhds hv.1 hv.2)]
            exact Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hv) ih)
        rw [heq_iter j q.2 hq2_ioo]
        exact hMq_bd j hj q hq
      have ⟨hgb1, hgb2, _⟩ := comp3_deriv_bounds
        (arccos_div_two_sqrt_contDiffOn3.contDiffAt (hUarc_open.mem_nhds (hKarc_sub ⟨q, hq, rfl⟩)))
        hq_cd_at (fun j hj => hMarc_bd j (by fin_cases hj <;> omega) _ ⟨q, hq, rfl⟩) hq_bd_at
      intro k hk
      fin_cases hk
      · rw [iteratedDeriv_one, hdev.self_of_nhds, abs_of_nonneg (Real.arccos_nonneg _)]
        exact (Real.arccos_le_pi _).trans (le_max_left _ _)
      · rw [iteratedDeriv_succ, iteratedDeriv_one, hdev.deriv_eq]
        exact hgb1.trans (le_trans (le_max_left _ _) (le_max_right _ _))
      · rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hdev.deriv.deriv_eq]
        rw [show deriv (deriv g_arc) q.2 = iteratedDeriv 2 g_arc q.2 by rw [iteratedDeriv_succ, iteratedDeriv_one]]
        exact hgb2.trans (le_trans (le_max_right _ _) (le_max_right _ _))
    have ⟨hcd_at, hd1, hd2, hd3⟩ := implicit_deriv_bounds_three hcO_pos hO_cd hth_cd rfl hY_contAt hsol_ev hLy_lb
      (fun j hj => hMO_bd j (by fin_cases hj <;> omega) _ ⟨q, hq, rfl⟩) hth_bd
    have hd2' : |iteratedDeriv 2 (Y_ext q.1) q.2| ≤ B2 := by
      refine hd2.trans (div_le_div_of_nonneg_right ?_ hcO_pos.le)
      have hsq : (1 + |deriv (Y_ext q.1) q.2|) ^ 2 ≤ (1 + B1) ^ 2 := by
        nlinarith only [hd1, abs_nonneg (deriv (Y_ext q.1) q.2), hB1_nn]
      nlinarith only [hMO_nn, hsq]
    have hd3' : |iteratedDeriv 3 (Y_ext q.1) q.2| ≤ B3 := by
      refine hd3.trans (div_le_div_of_nonneg_right ?_ hcO_pos.le)
      have hcu : (1 + |deriv (Y_ext q.1) q.2|) ^ 3 ≤ (1 + B1) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hd1]) 3
      have hm1 : M_O * (1 + |deriv (Y_ext q.1) q.2|) ^ 3 ≤ M_O * (1 + B1) ^ 3 :=
        mul_le_mul_of_nonneg_left hcu hMO_nn
      have hm2 : 3 * M_O * (1 + |deriv (Y_ext q.1) q.2|) * |iteratedDeriv 2 (Y_ext q.1) q.2| ≤
          3 * M_O * (1 + B1) * B2 := by
        have h12 : (1 + |deriv (Y_ext q.1) q.2|) * |iteratedDeriv 2 (Y_ext q.1) q.2| ≤ (1 + B1) * B2 :=
          mul_le_mul (by linarith only [hd1]) hd2' (abs_nonneg _) (by positivity)
        nlinarith only [hMO_nn, h12]
      linarith only [hm1, hm2]
    refine ⟨hcd_at, fun k hk => ?_⟩
    fin_cases hk
    · rw [iteratedDeriv_zero]
      have h1 := (hYext_spec q (hS_sub hq)).1.le
      have h2 : 2 * Real.sqrt q.2 ≤ B0 := by simp only [B0]; gcongr; exact hq.1.2.2
      exact (h1.trans h2).trans (le_trans (le_max_left _ _) (le_max_left _ _))
    · rw [iteratedDeriv_one]; exact hd1.trans (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact hd2'.trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact hd3'.trans (le_trans (le_max_right _ _) (le_max_right _ _))

/-! ### 3. Away from the turning point: forbidden side `u ≤ u_- - x0 / 2` -/

/-- Helper: `Ftilde u z` is strictly increasing in `z` on `{ z | 0 < z ∧ 4 * u < z ^ 2 }`. -/
private lemma Ftilde_strictMonoOn {u a b : ℝ} (ha0 : 0 < a) (h4a : 4 * u < a ^ 2) (_hab : a ≤ b) :
    StrictMonoOn (Ftilde u) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) ?_ ?_
  · refine Ftilde_contDiffOn3.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) ?_
    intro z hz
    have hz_pos : 0 < z := lt_of_lt_of_le ha0 hz.1
    exact ⟨hz_pos, by dsimp only [id]; nlinarith only [h4a, hz.1, ha0]⟩
  · intro z hz
    rw [interior_Icc] at hz
    have hz_pos : 0 < z := lt_of_lt_of_le ha0 hz.1.le
    have h4z : 4 * u < z ^ 2 := by nlinarith only [h4a, hz.1, ha0]
    rw [(hasDerivAt_Ftilde_z hz_pos h4z).deriv]
    have : 0 < z ^ 2 - 4 * u := sub_pos.mpr h4z
    positivity

/-- Helper definitions for the forbidden away-from-turn region. -/
private def bulkForbQ (F : SymbolFamily Par) (p : Par × ℝ) (u : ℝ) : ℝ :=
  bulkEps F p.1 p.2 * bulkQExt F p.1 p.2 u

private def bulkForbG (F : SymbolFamily Par) (p : Par × ℝ) (s : ℝ) : ℝ :=
  Real.log (bulkForbQ F p s + Real.sqrt (bulkForbQ F p s ^ 2 - 4 * s)) - Real.log 2

private def bulkForbAtilde (F : SymbolFamily Par) (x0 : ℝ) (p : Par × ℝ) (u : ℝ) : ℝ :=
  let uc := F.uMinus p.1 p.2 - x0 / 3
  Fmod uc (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 uc) -
    (1 / 2) * (uc * Real.log uc) +
    (1 / 2) * (uc - u) + ∫ s in u..uc, bulkForbG F p s

set_option maxHeartbeats 400000 in
/-- Steps 1–4 of the forbidden away-from-turn analysis: sign continuity, uniform extension margin
`εL > 0` past `u = 0`, joint continuity of `bulkForbAtilde`, and the exact identity
`Ftilde u (bulkEps * bulkWeberY u) = bulkForbAtilde F x0 p u` on `Icc 0 (u_- - x0 / 3)`. -/
private lemma bulk_forb_Atilde_setup {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ x0 : ℝ}
    {η : Par × ℝ → ℝ → ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hx0_pos : 0 < x0)
    (hglue : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), |u - F.uMinus μ X| < x0 →
      bulkWeberY F μ X u = 2 * bulkRho F μ X + (u - F.uMinus μ X) * η (μ, X) (u - F.uMinus μ X))
    (hη_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => η q.1 q.2) ((K ×ˢ Icc Jlo Jhi) ×ˢ Ioo (-x0) x0)) :
    let P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi
    let P_forb : Set (Par × ℝ) := {p | p ∈ P ∧ x0 / 2 ≤ F.uMinus p.1 p.2}
    let a : ℝ := -((c + σ) / 16)
    ∃ εL : ℝ, 0 < εL ∧ εL ≤ (c + σ) / 32 ∧
      (∀ p ∈ P_forb, bulkEps F p.1 p.2 = 1 ∨ bulkEps F p.1 p.2 = -1) ∧
      ContinuousOn (fun p : Par × ℝ => bulkEps F p.1 p.2) P_forb ∧
      ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkForbQ F q.1 q.2) (P_forb ×ˢ Icc a (c + σ)) ∧
      (∀ p ∈ P_forb, ∀ u ∈ Icc (-εL) (F.uMinus p.1 p.2 - x0 / 3),
        0 < bulkForbQ F p u ∧ 4 * u < bulkForbQ F p u ^ 2) ∧
      ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkForbAtilde F x0 q.1 q.2)
        {q | q ∈ P_forb ×ˢ Icc (-εL) (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3} ∧
      (∀ p ∈ P_forb, ∀ u ∈ Icc 0 (F.uMinus p.1 p.2 - x0 / 3),
        Ftilde u (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) = bulkForbAtilde F x0 p u) := by
  intro P P_forb a
  have hP_comp : IsCompact P := hK.prod isCompact_Icc
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have hctop_pos : 0 < c + σ := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hum_c : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) P :=
    bulk_uMinus_continuousOn hhyp hreg2 hband hgeom hoverlap
  have hPforb_comp : IsCompact P_forb := by
    have : CompactSpace ↑P := isCompact_iff_compactSpace.mp hP_comp
    have hcl : IsClosed {p : ↑P | x0 / 2 ≤ F.uMinus p.1.1 p.1.2} :=
      isClosed_le continuous_const hum_c.domRestrict
    have heq : P_forb = Subtype.val '' {p : ↑P | x0 / 2 ≤ F.uMinus p.1.1 p.1.2} := by
      ext p; simp only [P_forb, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]; tauto
    rw [heq]; exact hcl.isCompact.image continuous_subtype_val
  -- Step 1: On `P_forb`, `bulkEps F p.1 p.2` is `±1` and continuous (locally constant since `X ≠ B_0(0)`!)
  have hε_pm : ∀ p ∈ P_forb, bulkEps F p.1 p.2 = 1 ∨ bulkEps F p.1 p.2 = -1 := by
    intro p hp
    have hum_pos : 0 < F.uMinus p.1 p.2 := by linarith [hp.2]
    have hXne := (bulk_forb_sign hhyp hreg hband hgeom hoverlap hp.1.1 hp.1.2 hum_pos).1
    unfold bulkEps
    rcases lt_or_gt_of_ne hXne with hneg | hpos
    · right; rw [sign_neg (sub_neg.mpr hneg)]; norm_num
    · left; rw [sign_pos (sub_pos.mpr hpos)]; norm_num
  have hε_sq : ∀ p ∈ P_forb, bulkEps F p.1 p.2 ^ 2 = 1 := fun p hp => by
    rcases hε_pm p hp with h | h <;> simp [h]
  have hε_c : ContinuousOn (fun p : Par × ℝ => bulkEps F p.1 p.2) P_forb := by
    have hdiff_c : ContinuousOn (fun p : Par × ℝ => p.2 - F.B 0 p.1 0) P_forb := by
      have hB0 : ContinuousOn (fun p : Par × ℝ => F.B 0 p.1 0) P := by
        have h1 := (hreg.2.2 0 (Nat.zero_le 4)).comp
          ((continuous_fst.prodMk continuous_const).continuousOn (s := P))
          (fun p hp => ⟨hp.1, le_rfl, F.L_pos.le⟩)
        refine h1.congr fun p _ => ?_; simp [iteratedDerivWithin_zero]
      exact continuousOn_snd.sub (hB0.mono fun p hp => hp.1)
    intro p0 hp0
    have hum_pos : 0 < F.uMinus p0.1 p0.2 := by linarith [hp0.2]
    have hXne := (bulk_forb_sign hhyp hreg hband hgeom hoverlap hp0.1.1 hp0.1.2 hum_pos).1
    rcases lt_or_gt_of_ne hXne with hneg | hpos
    · have hev : ∀ᶠ p in 𝓝[P_forb] p0, p.2 - F.B 0 p.1 0 < 0 :=
        (hdiff_c p0 hp0).eventually (Iio_mem_nhds (sub_neg.mpr hneg))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with p hp
      unfold bulkEps; rw [sign_neg hp, sign_neg (sub_neg.mpr hneg)]
    · have hev : ∀ᶠ p in 𝓝[P_forb] p0, 0 < p.2 - F.B 0 p.1 0 :=
        (hdiff_c p0 hp0).eventually (Ioi_mem_nhds (sub_pos.mpr hpos))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with p hp
      unfold bulkEps; rw [sign_pos hp, sign_pos (sub_pos.mpr hpos)]
  -- Step 2: Regularity of `bulkForbQ` and choose `εL > 0`
  have ha_neg : a < 0 := by simp only [a]; linarith
  have ⟨_, _, hExt_c⟩ := bulkQExt_reg (Jlo := Jlo) (Jhi := Jhi) hhyp hreg hgeom
  let qEps : Par × ℝ → ℝ → ℝ := bulkForbQ F
  let ucut : Par × ℝ → ℝ := fun p => F.uMinus p.1 p.2 - x0 / 3
  have hucut_pos : ∀ p ∈ P_forb, x0 / 6 ≤ ucut p := fun p hp => by simp only [ucut]; linarith [hp.2]
  have hucut_le : ∀ p ∈ P_forb, ucut p ≤ c + σ := fun p hp => by
    have hup := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp.1.1 hp.1.2
    simp only [ucut]; linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hx0_pos]
  have hqEps_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => qEps q.1 q.2) (P_forb ×ˢ Icc a (c + σ)) := by
    have h0 : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkQExt F q.1.1 q.1.2 q.2) (P_forb ×ˢ Icc a (c + σ)) := by
      refine ((hExt_c 0 (Nat.zero_le 4)).mono (Set.prod_mono_left fun (p : Par × ℝ) (hp : p ∈ P_forb) => hp.1)).congr fun q _ => ?_
      simp [iteratedDerivWithin_zero]
    exact (hε_c.comp continuous_fst.continuousOn (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ P_forb ×ˢ Icc a (c + σ)) => hq.1)).mul h0
  have hqEps_pos_0 : ∀ p ∈ P_forb, ∀ u ∈ Icc 0 (ucut p), 0 < qEps p u ∧ 4 * u < qEps p u ^ 2 := by
    intro p hp u hu
    have hum_pos : 0 < F.uMinus p.1 p.2 := by linarith [hp.2]
    have hup := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp.1.1 hp.1.2
    have hu_lt : u < F.uMinus p.1 p.2 := by simp only [ucut] at hu; linarith [hu.2]
    have hu_L : u < F.L := lt_of_le_of_lt (hu.2.trans (hucut_le p hp)) hgeom.2.2.2
    have hnum := (bulk_forb_sign hhyp hreg hband hgeom hoverlap hp.1.1 hp.1.2 hum_pos).2.1 u ⟨hu.1, hu_lt.le⟩
    have ⟨g, hg⟩ := hhyp
    have hGpos : 0 < F.G 0 p.1 u := lt_of_lt_of_le (hg p.1 hp.1.1).gstar_pos ((hg p.1 hp.1.1).G0_lb u ⟨hu.1, hu_L.le⟩)
    have hLpos : 0 < F.L - u := by linarith
    have hext : bulkQExt F p.1 p.2 u = bulkQRaw F p.1 p.2 u := hestenes4_of_nonneg (bulkQRaw F p.1 p.2) hu.1
    have hq_pos : 0 < qEps p u := by
      simp only [qEps, bulkForbQ, hext]; unfold bulkQRaw
      rw [← mul_div_assoc]
      exact div_pos hnum (Real.sqrt_pos.mpr (mul_pos hLpos hGpos))
    refine ⟨hq_pos, ?_⟩
    rcases hu.1.eq_or_lt with rfl | hu_pos
    · nlinarith only [hq_pos]
    · have hT_neg := hup.2.2.2.1 u ⟨hu_pos.le, hu_lt⟩
      have hfac := four_mul_sub_bulkQRaw_sq (F := F) (μ := p.1) (X := p.2) (u := u) (mul_pos hLpos hGpos)
      have h4_neg : 4 * u - bulkQRaw F p.1 p.2 u ^ 2 < 0 := by
        rw [hfac]; exact div_neg_of_neg_of_pos hT_neg (mul_pos hLpos hGpos)
      have hsq : qEps p u ^ 2 = bulkQRaw F p.1 p.2 u ^ 2 := by
        simp only [qEps, bulkForbQ, hext, mul_pow, hε_sq p hp, one_mul]
      linarith
  let a0 : ℝ := -((c + σ) / 32)
  have ha0_gt : a < a0 := by simp only [a, a0]; linarith
  have hεL_ex : ∃ εL : ℝ, 0 < εL ∧ εL ≤ (c + σ) / 32 ∧
      ∀ p ∈ P_forb, ∀ u ∈ Icc (-εL) (ucut p), 0 < qEps p u ∧ 4 * u < qEps p u ^ 2 := by
    have hDom : IsCompact (P_forb ×ˢ Icc a0 0) := hPforb_comp.prod isCompact_Icc
    have : CompactSpace ↑(P_forb ×ˢ Icc a0 0) := isCompact_iff_compactSpace.mp hDom
    have hq_sub : ContinuousOn (fun q : (Par × ℝ) × ℝ => qEps q.1 q.2) (P_forb ×ˢ Icc a0 0) :=
      hqEps_c.mono (Set.prod_mono_right (Icc_subset_Icc ha0_gt.le hctop_pos.le))
    let Sbad : Set ↑(P_forb ×ˢ Icc a0 0) :=
      {q | qEps q.1.1 q.1.2 ≤ 0} ∪ {q | qEps q.1.1 q.1.2 ^ 2 ≤ 4 * q.1.2}
    have hSbad_cl : IsClosed Sbad :=
      (isClosed_le hq_sub.domRestrict continuous_const).union
        (isClosed_le (hq_sub.domRestrict.pow 2) (continuous_const.mul (continuous_snd.comp continuous_subtype_val)))
    let B : Set ℝ := (fun q : (Par × ℝ) × ℝ => q.2) '' (Subtype.val '' Sbad)
    have hB_cl : IsClosed B := ((hSbad_cl.isCompact.image continuous_subtype_val).image (by fun_prop)).isClosed
    have h0_not : (0 : ℝ) ∉ B := by
      rintro ⟨q, ⟨⟨q', hq'm⟩, hbad, rfl⟩, hq0⟩
      change q'.2 = 0 at hq0
      have hpos := hqEps_pos_0 q'.1 hq'm.1 0 ⟨le_rfl, (by linarith [hucut_pos q'.1 hq'm.1])⟩
      rcases hbad with h1 | h2
      · change qEps q'.1 q'.2 ≤ 0 at h1; rw [hq0] at h1; linarith [hpos.1]
      · change qEps q'.1 q'.2 ^ 2 ≤ 4 * q'.2 at h2; rw [hq0] at h2; linarith [hpos.2]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hB_cl.isOpen_compl 0 h0_not
    refine ⟨min ((c + σ) / 32) (δ / 2), lt_min (by positivity) (half_pos hδ_pos), min_le_left _ _, fun p hp u hu => ?_⟩
    rcases le_or_gt 0 u with hu0 | hu_neg
    · exact hqEps_pos_0 p hp u ⟨hu0, hu.2⟩
    · have hu_icc : u ∈ Icc a0 0 := ⟨by simp only [a0]; linarith [hu.1, min_le_left ((c + σ) / 32) (δ / 2)], hu_neg.le⟩
      have hu_ball : u ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hu_neg]
        have : -u ≤ δ / 2 := by linarith [hu.1, min_le_right ((c + σ) / 32) (δ / 2)]
        linarith
      have hnot : u ∉ B := fun hB => hball hu_ball hB
      constructor <;> by_contra hle <;> push Not at hle
      · exact hnot ⟨(p, u), ⟨⟨(p, u), ⟨hp, hu_icc⟩⟩, Or.inl hle, rfl⟩, rfl⟩
      · exact hnot ⟨(p, u), ⟨⟨(p, u), ⟨hp, hu_icc⟩⟩, Or.inr hle, rfl⟩, rfl⟩
  obtain ⟨εL, hεL_pos, hεL_le, hqEps_pos⟩ := hεL_ex
  let gForb : Par × ℝ → ℝ → ℝ := bulkForbG F
  let Atilde : Par × ℝ → ℝ → ℝ := bulkForbAtilde F x0
  -- Step 3: Joint continuity of `Atilde` on `S_fext`
  have hAcut_c : ContinuousOn (fun p : Par × ℝ =>
      Fmod (ucut p) (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p))) P_forb := by
    have huc_c : ContinuousOn ucut P_forb := (hum_c.mono fun (p : Par × ℝ) (hp : p ∈ P_forb) => hp.1).sub continuousOn_const
    have hYcut_c : ContinuousOn (fun p : Par × ℝ => bulkWeberY F p.1 p.2 (ucut p)) P_forb := by
      have hrew : ∀ p ∈ P_forb, bulkWeberY F p.1 p.2 (ucut p) =
          2 * bulkRho F p.1 p.2 + (-(x0 / 3)) * η p (-(x0 / 3)) := by
        intro p hp
        have huc_in : ucut p ∈ Icc 0 (c + σ) := ⟨by linarith [hucut_pos p hp], hucut_le p hp⟩
        have hdist : |ucut p - F.uMinus p.1 p.2| < x0 := by
          have : ucut p - F.uMinus p.1 p.2 = -(x0 / 3) := by simp only [ucut]; ring
          rw [this, abs_neg, abs_of_pos (by positivity)]; linarith
        have hg := hglue p.1 hp.1.1 p.2 hp.1.2 (ucut p) huc_in hdist
        have : ucut p - F.uMinus p.1 p.2 = -(x0 / 3) := by simp only [ucut]; ring
        rwa [this] at hg
      refine ContinuousOn.congr ?_ hrew
      have hrho_c := (bulk_rho_and_turn_slope hK hhyp hreg hband hgeom hoverlap).2.1
      have hη_slice : ContinuousOn (fun p : Par × ℝ => η p (-(x0 / 3))) P_forb :=
        hη_c.comp (continuousOn_id.prodMk continuousOn_const) fun p hp => ⟨hp.1, by linarith, by linarith⟩
      exact (continuousOn_const.mul (hrho_c.mono fun (p : Par × ℝ) (hp : p ∈ P_forb) => hp.1)).add (continuousOn_const.mul hη_slice)
    have hZcut_c : ContinuousOn (fun p : Par × ℝ => bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p)) P_forb :=
      hε_c.mul hYcut_c
    have hFt_c : ContinuousOn (fun p : Par × ℝ =>
        Ftilde (ucut p) (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p))) P_forb := by
      refine Ftilde_contDiffOn3.continuousOn.comp (huc_c.prodMk hZcut_c) ?_
      intro p hp
      have huc_pos : 0 < ucut p := by linarith [hucut_pos p hp]
      have huc_lt : ucut p < F.uMinus p.1 p.2 := by simp only [ucut]; linarith
      have hAF_pos := bulkAF_pos hhyp hreg hband hgeom hoverlap hp.1.1 hp.1.2 huc_pos.le huc_lt
      have hZgt : 2 * Real.sqrt (ucut p) < bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p) := by
        have hYeq : bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p) = (existsUnique_Fmod_eq huc_pos.le hAF_pos).choose := by
          unfold bulkWeberY
          simp only [huc_lt, huc_pos.le, hAF_pos, and_self, ↓reduceDIte]
          rw [← mul_assoc, ← sq, hε_sq p hp, one_mul]
        rw [hYeq]
        exact (existsUnique_Fmod_eq huc_pos.le hAF_pos).choose_spec.1.1
      have hsq : (2 * Real.sqrt (ucut p)) ^ 2 = 4 * ucut p := by rw [mul_pow, Real.sq_sqrt huc_pos.le]; ring
      exact ⟨lt_of_le_of_lt (by positivity) hZgt, by nlinarith only [hZgt, hsq, Real.sqrt_nonneg (ucut p)]⟩
    unfold Fmod
    exact hFt_c.add ((continuousOn_const.mul huc_c).mul (huc_c.log fun p hp => (by linarith [hucut_pos p hp] : 0 < ucut p).ne'))
  let S_fext : Set ((Par × ℝ) × ℝ) := {q | q ∈ P_forb ×ˢ Icc (-εL) (c + σ) ∧ q.2 ≤ ucut q.1}
  have hAtilde_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => Atilde q.1 q.2) S_fext := by
    have huc_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => ucut q.1) S_fext :=
      ((hum_c.mono fun (p : Par × ℝ) (hp : p ∈ P_forb) => hp.1).sub continuousOn_const).comp
        continuous_fst.continuousOn (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ S_fext) => hq.1.1)
    have h1 : ContinuousOn (fun q : (Par × ℝ) × ℝ =>
        Fmod (ucut q.1) (bulkEps F q.1.1 q.1.2 * bulkWeberY F q.1.1 q.1.2 (ucut q.1)) -
        (1 / 2) * (ucut q.1 * Real.log (ucut q.1)) + (1 / 2) * (ucut q.1 - q.2)) S_fext :=
      ((hAcut_c.comp continuous_fst.continuousOn (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ S_fext) => hq.1.1)).sub
        (continuousOn_const.mul (huc_c.mul (huc_c.log fun q hq => (by linarith [hucut_pos q.1 hq.1.1] : 0 < ucut q.1).ne')))).add
        (continuousOn_const.mul (huc_c.sub continuousOn_snd))
    have hint_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => ∫ s in q.2..(ucut q.1), gForb q.1 s) S_fext := by
      have hrew : ∀ q ∈ S_fext, (∫ s in q.2..(ucut q.1), gForb q.1 s) =
          (ucut q.1 - q.2) * ∫ t in (0 : ℝ)..1, gForb q.1 (q.2 + t * (ucut q.1 - q.2)) := by
        intro q hq
        rcases hq.2.eq_or_lt with heq | hlt
        · rw [heq]; simp
        · have hne : ucut q.1 - q.2 ≠ 0 := sub_ne_zero.mpr hlt.ne'
          have hsub := intervalIntegral.integral_comp_mul_add (f := gForb q.1) (a := (0 : ℝ)) (b := 1)
            (c := ucut q.1 - q.2) (d := q.2) hne
          have h1' : ∀ t : ℝ, (ucut q.1 - q.2) * t + q.2 = q.2 + t * (ucut q.1 - q.2) := fun t => by ring
          simp_rw [h1'] at hsub
          simp only [smul_eq_mul, zero_mul, one_mul, add_zero, add_sub_cancel] at hsub
          rw [hsub, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      refine ContinuousOn.congr ?_ hrew
      refine (huc_c.sub continuousOn_snd).mul (continuousOn_integral_Icc_of_continuousOn zero_le_one ?_)
      have harg : ContinuousOn (fun w : ((Par × ℝ) × ℝ) × ℝ => (w.1.1, w.1.2 + w.2 * (ucut w.1.1 - w.1.2)))
          (S_fext ×ˢ Icc (0 : ℝ) 1) := by
        have hw11 : ContinuousOn (fun w : ((Par × ℝ) × ℝ) × ℝ => w.1.1) (S_fext ×ˢ Icc (0 : ℝ) 1) :=
          (continuous_fst.comp continuous_fst).continuousOn
        have hw12 : ContinuousOn (fun w : ((Par × ℝ) × ℝ) × ℝ => w.1.2) (S_fext ×ˢ Icc (0 : ℝ) 1) :=
          (continuous_snd.comp continuous_fst).continuousOn
        have hwuc : ContinuousOn (fun w : ((Par × ℝ) × ℝ) × ℝ => ucut w.1.1) (S_fext ×ˢ Icc (0 : ℝ) 1) :=
          huc_c.comp continuous_fst.continuousOn (fun w hw => hw.1)
        exact hw11.prodMk (hw12.add (continuousOn_snd.mul (hwuc.sub hw12)))
      have hg_base : ContinuousOn (fun q : (Par × ℝ) × ℝ => gForb q.1 q.2) S_fext := by
        have hq_sub : ContinuousOn (fun q : (Par × ℝ) × ℝ => qEps q.1 q.2) S_fext :=
          hqEps_c.mono fun q hq => ⟨hq.1.1, by simp only [a]; linarith [hq.1.2.1, hεL_le], hq.1.2.2⟩
        refine log_add_sqrt_sub_four_contDiffOn3.continuousOn.comp (continuousOn_snd.prodMk hq_sub) ?_
        intro q hq; exact hqEps_pos q.1 hq.1.1 q.2 ⟨hq.1.2.1, hq.2⟩
      exact hg_base.comp harg fun ⟨⟨p, u⟩, t⟩ ⟨⟨⟨hp, hu1, hu2⟩, hle⟩, ht⟩ =>
        ⟨⟨hp, by nlinarith only [hu1, hle, ht.1, ht.2], by nlinarith only [hu2, hucut_le p hp, ht.1, ht.2]⟩,
          by nlinarith only [hle, ht.1, ht.2]⟩
    exact h1.add hint_c
  -- Step 4: Identity `Ftilde u (bulkEps * bulkWeberY u) = Atilde p u` on `Icc 0 (ucut p)`
  have hAtilde_eq : ∀ p ∈ P_forb, ∀ u ∈ Icc 0 (ucut p),
      Ftilde u (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) = Atilde p u := by
    intro p hp u hu
    have huc_pos : 0 < ucut p := by linarith [hucut_pos p hp]
    have huc_lt : ucut p < F.uMinus p.1 p.2 := by simp only [ucut]; linarith
    have hu_lt : u < F.uMinus p.1 p.2 := lt_of_le_of_lt hu.2 huc_lt
    have hAF_u_pos := bulkAF_pos hhyp hreg hband hgeom hoverlap hp.1.1 hp.1.2 hu.1 hu_lt
    have hAF_c_pos := bulkAF_pos hhyp hreg hband hgeom hoverlap hp.1.1 hp.1.2 huc_pos.le huc_lt
    have hFmod_u : Fmod u (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) = bulkAF F p.1 p.2 u := by
      have hYeq : bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u = (existsUnique_Fmod_eq hu.1 hAF_u_pos).choose := by
        unfold bulkWeberY
        simp only [hu_lt, hu.1, hAF_u_pos, and_self, ↓reduceDIte]
        rw [← mul_assoc, ← sq, hε_sq p hp, one_mul]
      rw [hYeq]; exact (existsUnique_Fmod_eq hu.1 hAF_u_pos).choose_spec.1.2
    have hFmod_c : Fmod (ucut p) (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p)) = bulkAF F p.1 p.2 (ucut p) := by
      have hYeq : bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p) = (existsUnique_Fmod_eq huc_pos.le hAF_c_pos).choose := by
        unfold bulkWeberY
        simp only [huc_lt, huc_pos.le, hAF_c_pos, and_self, ↓reduceDIte]
        rw [← mul_assoc, ← sq, hε_sq p hp, one_mul]
      rw [hYeq]; exact (existsUnique_Fmod_eq huc_pos.le hAF_c_pos).choose_spec.1.2
    have hFtilde_u : Ftilde u (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) =
        bulkAF F p.1 p.2 u - (1 / 2) * (u * Real.log u) := by
      rw [← hFmod_u]; unfold Fmod; ring
    rw [hFtilde_u]; simp only [Atilde, bulkForbAtilde]
    change _ = Fmod (ucut p) (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 (ucut p)) -
      (1 / 2) * (ucut p * Real.log (ucut p)) + (1 / 2) * (ucut p - u) + ∫ s in u..(ucut p), gForb p s
    rw [hFmod_c]
    have hg_cont : ContinuousOn (gForb p) (Icc u (ucut p)) := by
      have hq_c1 : ContinuousOn (qEps p) (Icc u (ucut p)) :=
        hqEps_c.comp (continuousOn_const.prodMk continuousOn_id) fun s hs =>
          ⟨hp, by dsimp only [id]; simp only [a]; linarith [hu.1, hs.1, hctop_pos], hs.2.trans (hucut_le p hp)⟩
      refine log_add_sqrt_sub_four_contDiffOn3.continuousOn.comp (continuousOn_id.prodMk hq_c1) ?_
      intro s hs; exact hqEps_pos p hp s ⟨by linarith [hu.1, hs.1], hs.2⟩
    have hint_g : IntervalIntegrable (gForb p) volume u (ucut p) := hg_cont.intervalIntegrable_of_Icc hu.2
    have hint_log : IntervalIntegrable (fun s : ℝ => (1 / 2) * Real.log s) volume u (ucut p) :=
      (intervalIntegral.intervalIntegrable_log').const_mul (1 / 2)
    have hlog_eval : ∫ s in u..(ucut p), (1 / 2) * Real.log s =
        (1 / 2) * (ucut p * Real.log (ucut p) - u * Real.log u - (ucut p - u)) := by
      rw [intervalIntegral.integral_const_mul, integral_log]; ring
    have hae_eq : ∀ᵐ s ∂volume, s ∈ uIoc u (ucut p) →
        arccoshR (bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s))) =
          gForb p s - (1 / 2) * Real.log s := by
      have hnull : volume ({(0 : ℝ)} : Set ℝ) = 0 := measure_singleton 0
      filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs0 hs
      rw [uIoc_of_le hu.2] at hs
      have hs_pos : 0 < s := lt_of_le_of_ne (le_trans hu.1 hs.1.le) (Ne.symm (by simpa using hs0))
      have hs_c : s ≤ c + σ := hs.2.trans (hucut_le p hp)
      have ⟨g, hg⟩ := hhyp
      have hGpos : 0 < F.G 0 p.1 s := lt_of_lt_of_le (hg p.1 hp.1.1).gstar_pos
        ((hg p.1 hp.1.1).G0_lb s ⟨hs_pos.le, hs_c.trans hgeom.2.2.2.le⟩)
      have hLpos : 0 < F.L - s := by linarith [hs_c, hgeom.2.2.2]
      have hq_rew : bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s)) =
          qEps p s / (2 * Real.sqrt s) := by
        symm; simp only [qEps, bulkForbQ]; unfold bulkQExt
        rw [hestenes4_of_nonneg (bulkQRaw F p.1 p.2) hs_pos.le, mul_div_assoc,
          bulkQRaw_div_two_sqrt hs_pos (mul_pos hLpos hGpos), ← mul_div_assoc]
      rw [hq_rew]
      have hpos := hqEps_pos p hp s ⟨by linarith, hs.2⟩
      rw [arccoshR_div_two_sqrt hs_pos hpos.2.le hpos.1]
      rfl
    have hcongr : ∫ s in u..(ucut p),
        arccoshR (bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s))) =
        ∫ s in u..(ucut p), (gForb p s - (1 / 2) * Real.log s) :=
      intervalIntegral.integral_congr_ae hae_eq
    have hint_diff : IntervalIntegrable
        (fun s => arccoshR (bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s))))
        volume u (ucut p) := by
      refine (intervalIntegrable_congr_ae ?_).mp (hint_g.sub hint_log)
      show ∀ᵐ s ∂volume.restrict (uIoc u (ucut p)),
        gForb p s - (1 / 2) * Real.log s =
          arccoshR (bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s)))
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hae_eq] with s hs hmem
      exact (hs hmem).symm
    have hint_tail : IntervalIntegrable
        (fun s => arccoshR (bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s))))
        volume (ucut p) (F.uMinus p.1 p.2) := by
      have hcont_t : ContinuousOn
          (fun s => arccoshR (bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s))))
          (Icc (ucut p) (F.uMinus p.1 p.2)) := by
        have hup := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp.1.1 hp.1.2
        have hrat : ContinuousOn
            (fun s => bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s)))
            (Icc (ucut p) (F.uMinus p.1 p.2)) := by
          refine (continuousOn_const.mul (continuousOn_const.sub ((hreg.2.1 p.1 hp.1.1).continuousOn.mono
            (Icc_subset_Icc huc_pos.le (by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2]))))).div ?_ ?_
          · refine continuousOn_const.mul (ContinuousOn.sqrt ?_)
            have hE_c : ContinuousOn (E0 F.L (F.G 0 p.1)) (Icc 0 F.L) := by
              unfold E0; exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (hreg.1.1 p.1 hp.1.1).continuousOn
            exact hE_c.mono (Icc_subset_Icc huc_pos.le (by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2]))
          · intro s hs
            have ⟨g, hg⟩ := hhyp
            have hs_pos : 0 < s := lt_of_lt_of_le huc_pos hs.1
            have hs_lt : s < F.L := lt_of_le_of_lt hs.2 (by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2])
            have hGpos : 0 < F.G 0 p.1 s := lt_of_lt_of_le (hg p.1 hp.1.1).gstar_pos ((hg p.1 hp.1.1).G0_lb s ⟨hs_pos.le, hs_lt.le⟩)
            have hEpos : 0 < E0 F.L (F.G 0 p.1) s := by
              unfold E0
              have : 0 < F.L - s := by linarith
              positivity
            positivity
        unfold arccoshR
        refine (hrat.add ((hrat.pow 2).sub continuousOn_const).sqrt).log ?_
        intro s hs
        have hum_pos : 0 < F.uMinus p.1 p.2 := by linarith [hp.2]
        have hs_pos : 0 < s := lt_of_lt_of_le huc_pos hs.1
        have hs_lt : s < F.L := lt_of_le_of_lt hs.2 (by linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2])
        have hpos_num := (bulk_forb_sign hhyp hreg hband hgeom hoverlap hp.1.1 hp.1.2 hum_pos).2.1 s ⟨hs_pos.le, hs.2⟩
        have ⟨g, hg⟩ := hhyp
        have hGpos : 0 < F.G 0 p.1 s := lt_of_lt_of_le (hg p.1 hp.1.1).gstar_pos ((hg p.1 hp.1.1).G0_lb s ⟨hs_pos.le, hs_lt.le⟩)
        have hEpos : 0 < E0 F.L (F.G 0 p.1) s := by
          unfold E0
          have : 0 < F.L - s := by linarith
          positivity
        have h1' : 0 < bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s)) := by positivity
        have h2' : 0 ≤ Real.sqrt ((bulkEps F p.1 p.2 * (p.2 - F.B 0 p.1 s) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) s))) ^ 2 - 1) :=
          Real.sqrt_nonneg _
        exact ne_of_gt (by dsimp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]; linarith only [h1', h2'])
      exact hcont_t.intervalIntegrable_of_Icc huc_lt.le
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint_diff hint_tail
    have hsub_int := intervalIntegral.integral_sub hint_g hint_log
    unfold bulkAF at *
    linarith only [hadj, hcongr, hsub_int, hlog_eval]
  exact ⟨εL, hεL_pos, hεL_le, hε_pm, hε_c, hqEps_c, hqEps_pos, hAtilde_c, hAtilde_eq⟩

omit [TopologicalSpace Par] in
private lemma bulkEps_mul_bulkWeberY_forb {F : SymbolFamily Par} {μ : Par} {X u : ℝ}
    (hε_sq : bulkEps F μ X ^ 2 = 1) (hu0 : 0 ≤ u) (hult : u < F.uMinus μ X)
    (hAF : 0 < bulkAF F μ X u) :
    2 * Real.sqrt u < bulkEps F μ X * bulkWeberY F μ X u ∧
      Fmod u (bulkEps F μ X * bulkWeberY F μ X u) = bulkAF F μ X u := by
  have hYeq : bulkEps F μ X * bulkWeberY F μ X u = (existsUnique_Fmod_eq hu0 hAF).choose := by
    unfold bulkWeberY
    simp only [hult, hu0, hAF, and_self, ↓reduceDIte]
    rw [← mul_assoc, ← sq, hε_sq, one_mul]
  rw [hYeq]
  exact (existsUnique_Fmod_eq hu0 hAF).choose_spec.1

set_option maxHeartbeats 400000 in
/-- Step 5 of the forbidden away-from-turn analysis: pointwise construction of `Z_fext` on
`S_fext' := { q ∈ P_forb ×ˢ Icc (-εL') (c + σ) | q.2 ≤ u_- - x0 / 3 }`. -/
private lemma bulk_forb_Zext_build {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ x0 εL : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hx0_pos : 0 < x0) (hεL_pos : 0 < εL)
    (hPf_ne : ({p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2}).Nonempty)
    (hε_pm : ∀ p ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2},
      bulkEps F p.1 p.2 = 1 ∨ bulkEps F p.1 p.2 = -1)
    (hAtilde_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkForbAtilde F x0 q.1 q.2)
      {q | q ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2} ×ˢ Icc (-εL) (c + σ) ∧
        q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3})
    (hAtilde_eq : ∀ p ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2},
      ∀ u ∈ Icc 0 (F.uMinus p.1 p.2 - x0 / 3),
        Ftilde u (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) = bulkForbAtilde F x0 p u) :
    let P_forb : Set (Par × ℝ) := {p | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2}
    ∃ (εL' c_A0 z_lo z_hi : ℝ) (Z_fext : Par × ℝ → ℝ → ℝ),
      0 < εL' ∧ εL' ≤ εL ∧ 0 < c_A0 ∧ 0 < z_lo ∧ z_lo < z_hi ∧
      (∀ p ∈ P_forb, c_A0 ≤ bulkForbAtilde F x0 p 0) ∧
      (∀ q ∈ {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3},
        0 < Z_fext q.1 q.2 ∧ 4 * q.2 < Z_fext q.1 q.2 ^ 2 ∧
        Z_fext q.1 q.2 ≤ z_hi ∧ Ftilde q.2 (Z_fext q.1 q.2) = bulkForbAtilde F x0 q.1 q.2) ∧
      (∀ p ∈ P_forb, ∀ u ∈ Icc 0 (F.uMinus p.1 p.2 - x0 / 3),
        Z_fext p u = bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) ∧
      (∀ q ∈ {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3},
        q.2 < 0 → Z_fext q.1 q.2 ∈ Ioo z_lo z_hi) := by
  intro P_forb
  let P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi
  have hP_comp : IsCompact P := hK.prod isCompact_Icc
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have hctop_pos : 0 < c + σ := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hum_c : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) P :=
    bulk_uMinus_continuousOn hhyp hreg2 hband hgeom hoverlap
  have hPforb_comp : IsCompact P_forb := by
    have : CompactSpace ↑P := isCompact_iff_compactSpace.mp hP_comp
    have hcl : IsClosed {p : ↑P | x0 / 2 ≤ F.uMinus p.1.1 p.1.2} :=
      isClosed_le continuous_const hum_c.domRestrict
    have heq : P_forb = Subtype.val '' {p : ↑P | x0 / 2 ≤ F.uMinus p.1.1 p.1.2} := by
      ext p; simp only [P_forb, P, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]; tauto
    rw [heq]; exact hcl.isCompact.image continuous_subtype_val
  let Atilde : Par × ℝ → ℝ → ℝ := bulkForbAtilde F x0
  let ucut : Par × ℝ → ℝ := fun p => F.uMinus p.1 p.2 - x0 / 3
  have hε_sq : ∀ p ∈ P_forb, bulkEps F p.1 p.2 ^ 2 = 1 := fun p hp => by
    rcases hε_pm p hp with h | h <;> simp [h]
  have hucut_pos : ∀ p ∈ P_forb, x0 / 6 ≤ ucut p := fun p hp => by simp only [ucut]; linarith [hp.2]
  obtain ⟨CY, hCY_pos, hCY_bd⟩ := bulkWeberY_bound hK hhyp hreg hband hgeom hoverlap
  have hCY_nn : 0 ≤ CY := hCY_pos.le
  have hAt0_c : ContinuousOn (fun p : Par × ℝ => Atilde p 0) P_forb := by
    change ContinuousOn ((fun q : (Par × ℝ) × ℝ => bulkForbAtilde F x0 q.1 q.2) ∘ fun p : Par × ℝ => (p, (0 : ℝ))) P_forb
    exact hAtilde_c.comp (continuousOn_id.prodMk continuousOn_const) fun p hp =>
      ⟨⟨hp, by linarith, hctop_pos.le⟩, by linarith [hp.2, hx0_pos]⟩
  obtain ⟨pA0, hpA0, hmin_A0⟩ := hPforb_comp.exists_isMinOn hPf_ne hAt0_c
  let c_A0 : ℝ := Atilde pA0 0
  have hcA0_pos : 0 < c_A0 := by
    have h1 := hAtilde_eq pA0 hpA0 0 ⟨le_rfl, by linarith [hpA0.2, hx0_pos]⟩
    have hAF0 := bulkAF_pos hhyp hreg hband hgeom hoverlap hpA0.1.1 hpA0.1.2 le_rfl (by linarith [hpA0.2])
    have ⟨_, hF0⟩ := bulkEps_mul_bulkWeberY_forb (hε_sq pA0 hpA0) le_rfl (by linarith [hpA0.2]) hAF0
    unfold Fmod at hF0; simp only [zero_mul, mul_zero, add_zero] at hF0
    simp only [c_A0]; linarith only [h1, hF0, hAF0]
  let z_lo : ℝ := Real.sqrt c_A0
  let z_hi : ℝ := CY + 2 * Real.sqrt (c + σ) + 1
  have hzlo_pos : 0 < z_lo := Real.sqrt_pos.mpr hcA0_pos
  have hzhi_gt : z_lo < z_hi := by
    have h1 : (bulkEps F pA0.1 pA0.2 * bulkWeberY F pA0.1 pA0.2 0) ^ 2 = 4 * c_A0 := by
      have heq := hAtilde_eq pA0 hpA0 0 ⟨le_rfl, by linarith [hpA0.2, hx0_pos]⟩
      have hAF0 := bulkAF_pos hhyp hreg hband hgeom hoverlap hpA0.1.1 hpA0.1.2 le_rfl (by linarith [hpA0.2])
      have hZpos : 0 < bulkEps F pA0.1 pA0.2 * bulkWeberY F pA0.1 pA0.2 0 := by
        simpa using (bulkEps_mul_bulkWeberY_forb (hε_sq pA0 hpA0) le_rfl (by linarith [hpA0.2]) hAF0).1
      unfold Ftilde at heq; simp only [mul_zero, sub_zero, zero_mul, Real.sqrt_sq hZpos.le] at heq
      simp only [c_A0]; linarith
    have habs : |bulkEps F pA0.1 pA0.2 * bulkWeberY F pA0.1 pA0.2 0| ≤ CY := by
      rw [abs_mul]; rcases hε_pm pA0 hpA0 with h | h <;>
        simp [h, hCY_bd pA0.1 hpA0.1.1 pA0.2 hpA0.1.2 0 ⟨le_rfl, hctop_pos.le⟩]
    have hsq : z_lo ^ 2 = c_A0 := Real.sq_sqrt hcA0_pos.le
    have hle : 2 * z_lo ≤ CY := by
      nlinarith only [h1, habs, hsq, sq_abs (bulkEps F pA0.1 pA0.2 * bulkWeberY F pA0.1 pA0.2 0),
        abs_nonneg (bulkEps F pA0.1 pA0.2 * bulkWeberY F pA0.1 pA0.2 0), hzlo_pos, hCY_nn]
    simp only [z_hi]; linarith [Real.sqrt_nonneg (c + σ)]
  have hεL'_ex : ∃ εL' : ℝ, 0 < εL' ∧ εL' ≤ εL ∧
      ∀ p ∈ P_forb, ∀ u ∈ Icc (-εL') 0, Ftilde u z_lo < Atilde p u ∧ Atilde p u < Ftilde u z_hi := by
    have hDom : IsCompact (P_forb ×ˢ Icc (-εL) 0) := hPforb_comp.prod isCompact_Icc
    have : CompactSpace ↑(P_forb ×ˢ Icc (-εL) 0) := isCompact_iff_compactSpace.mp hDom
    have hA_sub : ContinuousOn (fun q : (Par × ℝ) × ℝ => Atilde q.1 q.2) (P_forb ×ˢ Icc (-εL) 0) :=
      hAtilde_c.mono fun q hq => ⟨⟨hq.1, hq.2.1, hq.2.2.trans hctop_pos.le⟩, hq.2.2.trans (by linarith [hq.1.2, hx0_pos])⟩
    have hFlo_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => Ftilde q.2 z_lo) (P_forb ×ˢ Icc (-εL) 0) :=
      Ftilde_contDiffOn3.continuousOn.comp (continuousOn_snd.prodMk continuousOn_const)
        fun q hq => ⟨hzlo_pos, by nlinarith only [hq.2.2, hzlo_pos]⟩
    have hFhi_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => Ftilde q.2 z_hi) (P_forb ×ˢ Icc (-εL) 0) :=
      Ftilde_contDiffOn3.continuousOn.comp (continuousOn_snd.prodMk continuousOn_const)
        fun q hq => ⟨by linarith, by nlinarith only [hq.2.2, hzlo_pos, hzhi_gt]⟩
    let Sbad : Set ↑(P_forb ×ˢ Icc (-εL) 0) :=
      {q | Atilde q.1.1 q.1.2 ≤ Ftilde q.1.2 z_lo} ∪ {q | Ftilde q.1.2 z_hi ≤ Atilde q.1.1 q.1.2}
    have hSbad_cl : IsClosed Sbad :=
      (isClosed_le hA_sub.domRestrict hFlo_c.domRestrict).union (isClosed_le hFhi_c.domRestrict hA_sub.domRestrict)
    let B : Set ℝ := (fun q : (Par × ℝ) × ℝ => q.2) '' (Subtype.val '' Sbad)
    have hB_cl : IsClosed B := ((hSbad_cl.isCompact.image continuous_subtype_val).image (by fun_prop)).isClosed
    have h0_not : (0 : ℝ) ∉ B := by
      rintro ⟨q, ⟨⟨q', hq'm⟩, hbad, rfl⟩, hq0⟩
      change q'.2 = 0 at hq0
      have hge : c_A0 ≤ Atilde q'.1 0 := isMinOn_iff.mp hmin_A0 q'.1 hq'm.1
      have hFlo0 : Ftilde 0 z_lo = (1 / 4) * c_A0 := by
        unfold Ftilde; simp only [mul_zero, sub_zero, zero_mul, add_zero, Real.sqrt_sq hzlo_pos.le]
        rw [div_mul_eq_mul_div, ← sq, Real.sq_sqrt hcA0_pos.le]; ring
      have hFhi0 : Ftilde 0 z_hi = (1 / 4) * z_hi ^ 2 := by
        unfold Ftilde; simp only [mul_zero, sub_zero, zero_mul, add_zero, Real.sqrt_sq (by linarith : 0 ≤ z_hi)]; ring
      have hAt0_le : Atilde q'.1 0 ≤ (1 / 4) * CY ^ 2 := by
        have heq := hAtilde_eq q'.1 hq'm.1 0 ⟨le_rfl, by linarith [hq'm.1.2, hx0_pos]⟩
        have hAF0 := bulkAF_pos hhyp hreg hband hgeom hoverlap hq'm.1.1.1 hq'm.1.1.2 le_rfl (by linarith [hq'm.1.2])
        have hZpos : 0 < bulkEps F q'.1.1 q'.1.2 * bulkWeberY F q'.1.1 q'.1.2 0 := by
          simpa using (bulkEps_mul_bulkWeberY_forb (hε_sq q'.1 hq'm.1) le_rfl (by linarith [hq'm.1.2]) hAF0).1
        have habs : |bulkEps F q'.1.1 q'.1.2 * bulkWeberY F q'.1.1 q'.1.2 0| ≤ CY := by
          rw [abs_mul]; rcases hε_pm q'.1 hq'm.1 with h | h <;>
            simp [h, hCY_bd q'.1.1 hq'm.1.1.1 q'.1.2 hq'm.1.1.2 0 ⟨le_rfl, hctop_pos.le⟩]
        unfold Ftilde at heq; simp only [mul_zero, sub_zero, zero_mul, add_zero, Real.sqrt_sq hZpos.le] at heq
        simp only [Atilde]
        nlinarith only [heq, habs, sq_abs (bulkEps F q'.1.1 q'.1.2 * bulkWeberY F q'.1.1 q'.1.2 0),
          abs_nonneg (bulkEps F q'.1.1 q'.1.2 * bulkWeberY F q'.1.1 q'.1.2 0), hCY_nn]
      rcases hbad with h1 | h2
      · change Atilde q'.1 q'.2 ≤ Ftilde q'.2 z_lo at h1; rw [hq0, hFlo0] at h1; linarith only [h1, hge, hcA0_pos]
      · change Ftilde q'.2 z_hi ≤ Atilde q'.1 q'.2 at h2; rw [hq0, hFhi0] at h2
        have : CY < z_hi := by simp only [z_hi]; linarith [Real.sqrt_nonneg (c + σ)]
        nlinarith only [h2, hAt0_le, this, hCY_nn]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hB_cl.isOpen_compl 0 h0_not
    use min εL (δ / 2)
    refine ⟨lt_min hεL_pos (half_pos hδ_pos), min_le_left _ _, fun p hp u hu => ?_⟩
    have hu_icc : u ∈ Icc (-εL) 0 := ⟨by linarith [hu.1, min_le_left εL (δ / 2)], hu.2⟩
    have hu_ball : u ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hu.2]
      have : -u ≤ δ / 2 := by linarith [hu.1, min_le_right εL (δ / 2)]
      linarith
    have hnot : u ∉ B := fun hB => hball hu_ball hB
    constructor <;> by_contra hle <;> push Not at hle
    · exact hnot ⟨(p, u), ⟨⟨(p, u), ⟨hp, hu_icc⟩⟩, Or.inl hle, rfl⟩, rfl⟩
    · exact hnot ⟨(p, u), ⟨⟨(p, u), ⟨hp, hu_icc⟩⟩, Or.inr hle, rfl⟩, rfl⟩
  obtain ⟨εL', hεL'_pos, hεL'_le, hF_bracket⟩ := hεL'_ex
  have hzneg_ex : ∀ p ∈ P_forb, ∀ u ∈ Icc (-εL') 0,
      ∃! z, z ∈ Ioo z_lo z_hi ∧ Ftilde u z = Atilde p u := by
    intro p hp u hu
    have hcont : ContinuousOn (Ftilde u) (Icc z_lo z_hi) :=
      Ftilde_contDiffOn3.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun z hz => ⟨lt_of_lt_of_le hzlo_pos hz.1, by simp only [id_eq]; nlinarith only [hu.2, hz.1, hzlo_pos]⟩
    have ⟨hlo, hhi⟩ := hF_bracket p hp u hu
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hzhi_gt.le hcont ⟨hlo.le, hhi.le⟩
    have hz_ioo : z ∈ Ioo z_lo z_hi := ⟨lt_of_le_of_ne hz_mem.1 (fun h => by rw [← h] at hz_eq; linarith),
      lt_of_le_of_ne hz_mem.2 (fun h => by rw [h] at hz_eq; linarith)⟩
    refine ⟨z, ⟨hz_ioo, hz_eq⟩, fun z' ⟨hz'ioo, hz'eq⟩ => ?_⟩
    exact (Ftilde_strictMonoOn hzlo_pos (by nlinarith only [hu.2, hzlo_pos]) hzhi_gt.le).injOn
      (Ioo_subset_Icc_self hz'ioo) (Ioo_subset_Icc_self hz_ioo) (hz'eq.trans hz_eq.symm)
  classical
  let S_fext' : Set ((Par × ℝ) × ℝ) := {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ ucut q.1}
  let Z_fext : Par × ℝ → ℝ → ℝ := fun p u =>
    if 0 ≤ u then bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u
    else if h : p ∈ P_forb ∧ u ∈ Icc (-εL') 0 then (hzneg_ex p h.1 u h.2).choose else 0
  have hZ_spec_goal : ∀ q ∈ S_fext',
      0 < Z_fext q.1 q.2 ∧ 4 * q.2 < Z_fext q.1 q.2 ^ 2 ∧
      Z_fext q.1 q.2 ≤ z_hi ∧ Ftilde q.2 (Z_fext q.1 q.2) = bulkForbAtilde F x0 q.1 q.2 := by
    intro q hq
    by_cases hu0 : 0 ≤ q.2
    · have hZeq : Z_fext q.1 q.2 = bulkEps F q.1.1 q.1.2 * bulkWeberY F q.1.1 q.1.2 q.2 := by
        simp only [Z_fext, hu0, ↓reduceIte]
      rw [hZeq]
      have hult : q.2 < F.uMinus q.1.1 q.1.2 := by linarith [hq.2, show ucut q.1 = F.uMinus q.1.1 q.1.2 - x0 / 3 from rfl]
      have hAF := bulkAF_pos hhyp hreg hband hgeom hoverlap hq.1.1.1.1 hq.1.1.1.2 hu0 hult
      have hZgt := (bulkEps_mul_bulkWeberY_forb (hε_sq q.1 hq.1.1) hu0 hult hAF).1
      have hsq : (2 * Real.sqrt q.2) ^ 2 = 4 * q.2 := by rw [mul_pow, Real.sq_sqrt hu0]; ring
      have habs : |bulkEps F q.1.1 q.1.2 * bulkWeberY F q.1.1 q.1.2 q.2| ≤ CY := by
        rw [abs_mul]; rcases hε_pm q.1 hq.1.1 with h | h <;>
          simp [h, hCY_bd q.1.1 hq.1.1.1.1 q.1.2 hq.1.1.1.2 q.2 ⟨hu0, hq.1.2.2⟩]
      refine ⟨lt_of_le_of_lt (by positivity) hZgt, by nlinarith only [hZgt, hsq, Real.sqrt_nonneg q.2],
        (le_abs_self _).trans (habs.trans (by simp only [z_hi]; linarith [Real.sqrt_nonneg (c + σ)])),
        hAtilde_eq q.1 hq.1.1 q.2 ⟨hu0, hq.2⟩⟩
    · have hu_neg : q.2 < 0 := not_le.mp hu0
      have hmem : q.1 ∈ P_forb ∧ q.2 ∈ Icc (-εL') 0 := ⟨hq.1.1, hq.1.2.1, hu_neg.le⟩
      have hZeq : Z_fext q.1 q.2 = (hzneg_ex q.1 hmem.1 q.2 hmem.2).choose := by
        simp only [Z_fext, hu0, ↓reduceIte, hmem.1, hmem.2, and_self, ↓reduceDIte]
      rw [hZeq]
      have hsp := (hzneg_ex q.1 hmem.1 q.2 hmem.2).choose_spec.1
      exact ⟨lt_trans hzlo_pos hsp.1.1, by nlinarith only [hu_neg, hzlo_pos, hsp.1.1], hsp.1.2.le, hsp.2⟩
  have hZ_neg_goal : ∀ q ∈ S_fext', q.2 < 0 → Z_fext q.1 q.2 ∈ Ioo z_lo z_hi := by
    intro q hq hu_neg
    have hmem : q.1 ∈ P_forb ∧ q.2 ∈ Icc (-εL') 0 := ⟨hq.1.1, hq.1.2.1, hu_neg.le⟩
    have hZeq : Z_fext q.1 q.2 = (hzneg_ex q.1 hmem.1 q.2 hmem.2).choose := by
      simp only [Z_fext, not_le.mpr hu_neg, ↓reduceIte, hmem.1, hmem.2, and_self, ↓reduceDIte]
    rw [hZeq]; exact (hzneg_ex q.1 hmem.1 q.2 hmem.2).choose_spec.1.1
  have hA0_lb_goal : ∀ p ∈ P_forb, c_A0 ≤ bulkForbAtilde F x0 p 0 := fun p hp => isMinOn_iff.mp hmin_A0 p hp
  have hZ_pos_goal : ∀ p ∈ P_forb, ∀ u ∈ Icc 0 (F.uMinus p.1 p.2 - x0 / 3),
      Z_fext p u = bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u :=
    fun p _ u hu => by simp only [Z_fext, hu.1, ↓reduceIte]
  exact ⟨εL', c_A0, z_lo, z_hi, Z_fext, hεL'_pos, hεL'_le, hcA0_pos, hzlo_pos, hzhi_gt,
    hA0_lb_goal, hZ_spec_goal, hZ_pos_goal, hZ_neg_goal⟩

set_option maxHeartbeats 400000 in
/-- Step 6 of the forbidden away-from-turn analysis: joint continuity of `Z_fext` on `S_fext'`
via compact cluster-point uniqueness. -/
private lemma bulk_forb_Zext_cont {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ x0 εL εL' c_A0 z_lo z_hi : ℝ}
    {Z_fext : Par × ℝ → ℝ → ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hx0_pos : 0 < x0) (hεL'_le : εL' ≤ εL) (hcA0_pos : 0 < c_A0) (hzlo_pos : 0 < z_lo) (hzhi_gt : z_lo < z_hi)
    (hε_pm : ∀ p ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2},
      bulkEps F p.1 p.2 = 1 ∨ bulkEps F p.1 p.2 = -1)
    (hAtilde_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkForbAtilde F x0 q.1 q.2)
      {q | q ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2} ×ˢ Icc (-εL) (c + σ) ∧
        q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3})
    (hA0_lb : ∀ p ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2},
      c_A0 ≤ bulkForbAtilde F x0 p 0)
    (hZfext_spec : ∀ q ∈ {q | q ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2} ×ˢ Icc (-εL') (c + σ) ∧
        q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3},
      0 < Z_fext q.1 q.2 ∧ 4 * q.2 < Z_fext q.1 q.2 ^ 2 ∧
      Z_fext q.1 q.2 ≤ z_hi ∧ Ftilde q.2 (Z_fext q.1 q.2) = bulkForbAtilde F x0 q.1 q.2)
    (hZfext_pos : ∀ p ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2},
      ∀ u ∈ Icc 0 (F.uMinus p.1 p.2 - x0 / 3),
        Z_fext p u = bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u)
    (hZfext_neg_mem : ∀ q ∈ {q | q ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2} ×ˢ Icc (-εL') (c + σ) ∧
        q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3},
      q.2 < 0 → Z_fext q.1 q.2 ∈ Ioo z_lo z_hi) :
    let P_forb : Set (Par × ℝ) := {p | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2}
    ContinuousOn (fun q : (Par × ℝ) × ℝ => Z_fext q.1 q.2)
      {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3} := by
  intro P_forb
  let Atilde : Par × ℝ → ℝ → ℝ := bulkForbAtilde F x0
  let ucut : Par × ℝ → ℝ := fun p => F.uMinus p.1 p.2 - x0 / 3
  let S_fext' : Set ((Par × ℝ) × ℝ) := {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ ucut q.1}
  have hε_sq : ∀ p ∈ P_forb, bulkEps F p.1 p.2 ^ 2 = 1 := fun p hp => by
    rcases hε_pm p hp with h | h <;> simp [h]
  intro q0 hq0
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
    (eventually_nhdsWithin_of_forall fun q hq => ⟨(hZfext_spec q hq).1.le, (hZfext_spec q hq).2.2.1⟩)
    fun z _ hz => ?_
  let l : Filter ((Par × ℝ) × ℝ) := 𝓝[S_fext'] q0 ⊓ Filter.comap (fun q => Z_fext q.1 q.2) (𝓝 z)
  have hl_ne : l.NeBot := by
    have hmap : (Filter.map (fun q : (Par × ℝ) × ℝ => Z_fext q.1 q.2) l).NeBot := by
      dsimp only [l]; rw [inf_comm, Filter.push_pull']; exact hz
    exact hmap.of_map
  have hl_q : Tendsto id l (𝓝[S_fext'] q0) := tendsto_id.mono_left inf_le_left
  have hl_z : Tendsto (fun q => Z_fext q.1 q.2) l (𝓝 z) := tendsto_comap.mono_left inf_le_right
  have hl_S : ∀ᶠ q in l, q ∈ S_fext' := Filter.mem_inf_of_left self_mem_nhdsWithin
  have hu_lim : Tendsto (fun q : (Par × ℝ) × ℝ => q.2) l (𝓝 q0.2) :=
    continuous_snd.continuousAt.tendsto.comp (hl_q.mono_right nhdsWithin_le_nhds)
  have hS_sub_L : S_fext' ⊆ {q | q ∈ P_forb ×ˢ Icc (-εL) (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3} :=
    fun q hq => ⟨⟨hq.1.1, by linarith [hq.1.2.1, hεL'_le], hq.1.2.2⟩, hq.2⟩
  have hA_lim : Tendsto (fun q : (Par × ℝ) × ℝ => Atilde q.1 q.2) l (𝓝 (Atilde q0.1 q0.2)) :=
    ((hAtilde_c.mono hS_sub_L) q0 hq0).tendsto.comp hl_q
  have hz_nn : 0 ≤ z := ge_of_tendsto hl_z (by filter_upwards [hl_S] with q hq; exact (hZfext_spec q hq).1.le)
  have hz_sq_ge : 4 * q0.2 ≤ z ^ 2 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hu_lim) (hl_z.pow 2)
      (by filter_upwards [hl_S] with q hq; exact (hZfext_spec q hq).2.1.le)
  rcases lt_or_ge q0.2 0 with hq0_neg | hq0_nn
  · have hev_neg : ∀ᶠ q in l, q.2 < 0 := hu_lim.eventually (Iio_mem_nhds hq0_neg)
    have hz_mem : z ∈ Icc z_lo z_hi := by
      refine ⟨ge_of_tendsto hl_z ?_, le_of_tendsto hl_z ?_⟩
      · filter_upwards [hl_S, hev_neg] with q hq hqn
        exact (hZfext_neg_mem q hq hqn).1.le
      · filter_upwards [hl_S] with q hq; exact (hZfext_spec q hq).2.2.1
    have hopen : IsOpen {r : ℝ × ℝ | 0 < r.2 ∧ 4 * r.1 < r.2 ^ 2} :=
      (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (by fun_prop : Continuous fun r : ℝ × ℝ => 4 * r.1)
          (by fun_prop : Continuous fun r : ℝ × ℝ => r.2 ^ 2))
    have hmem0 : (q0.2, z) ∈ {r : ℝ × ℝ | 0 < r.2 ∧ 4 * r.1 < r.2 ^ 2} :=
      ⟨lt_of_lt_of_le hzlo_pos hz_mem.1, by nlinarith only [hq0_neg, hzlo_pos, hz_mem.1]⟩
    have hFt_lim : Tendsto (fun q : (Par × ℝ) × ℝ => Ftilde q.2 (Z_fext q.1 q.2)) l (𝓝 (Ftilde q0.2 z)) :=
      (Ftilde_contDiffOn3.continuousOn.continuousAt (hopen.mem_nhds hmem0)).tendsto.comp (hu_lim.prodMk_nhds hl_z)
    have hFeq : Ftilde q0.2 z = Atilde q0.1 q0.2 :=
      tendsto_nhds_unique hFt_lim (hA_lim.congr' (by filter_upwards [hl_S] with q hq; exact (hZfext_spec q hq).2.2.2.symm))
    have h0sp := hZfext_spec q0 hq0
    have hZ0_mem := hZfext_neg_mem q0 hq0 hq0_neg
    exact (Ftilde_strictMonoOn hzlo_pos (by nlinarith only [hq0_neg, hzlo_pos]) hzhi_gt.le).injOn
      hz_mem (Ioo_subset_Icc_self hZ0_mem) (hFeq.trans h0sp.2.2.2.symm)
  · have hz_pos : 0 < z := by
      rcases hq0_nn.eq_or_lt with h0 | hpos
      · by_contra hnot
        have hz0 : z = 0 := le_antisymm (not_lt.mp hnot) hz_nn
        have hev_small : ∀ᶠ q in l, Z_fext q.1 q.2 < z_lo :=
          hl_z.eventually (Iio_mem_nhds (by rw [hz0]; exact hzlo_pos))
        have hle_ev : ∀ᶠ q in l, Atilde q.1 q.2 ≤ (1 / 4) * Z_fext q.1 q.2 ^ 2 - (1 / 2) * (q.2 * Real.log q.2) := by
          filter_upwards [hl_S, hev_small] with q hq hZ_lt
          have hq2_nn : 0 ≤ q.2 := by
            by_contra hneg; push Not at hneg
            linarith [(hZfext_neg_mem q hq hneg).1, hZ_lt]
          have hsp := hZfext_spec q hq
          have hge2 : 2 * Real.sqrt q.2 ≤ Z_fext q.1 q.2 := by
            have hsq : (2 * Real.sqrt q.2) ^ 2 = 4 * q.2 := by rw [mul_pow, Real.sq_sqrt hq2_nn]; ring
            nlinarith only [hsp.1, hsp.2.1, hsq, Real.sqrt_nonneg q.2]
          have hFmod_le : Fmod q.2 (Z_fext q.1 q.2) ≤ (1 / 4) * Z_fext q.1 q.2 ^ 2 := by
            rw [Fmod_eq_integral hq2_nn hge2]
            have hmono : (∫ t in (2 * Real.sqrt q.2)..(Z_fext q.1 q.2), (1 / 2) * Real.sqrt (t ^ 2 - 4 * q.2)) ≤
                ∫ t in (2 * Real.sqrt q.2)..(Z_fext q.1 q.2), (1 / 2) * t := by
              refine intervalIntegral.integral_mono_on hge2
                (Continuous.intervalIntegrable (by fun_prop) _ _)
                (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
              have hsq_le : Real.sqrt (t ^ 2 - 4 * q.2) ≤ t := by
                rw [Real.sqrt_le_iff]; exact ⟨by linarith [ht.1, Real.sqrt_nonneg q.2], by linarith⟩
              linarith
            have heval : ∫ t in (2 * Real.sqrt q.2)..(Z_fext q.1 q.2), (1 / 2) * t =
                (1 / 4) * (Z_fext q.1 q.2 ^ 2 - (2 * Real.sqrt q.2) ^ 2) := by
              rw [intervalIntegral.integral_const_mul, integral_id]; ring
            have hsq4 : (2 * Real.sqrt q.2) ^ 2 = 4 * q.2 := by rw [mul_pow, Real.sq_sqrt hq2_nn]; ring
            linarith only [hmono, heval, hsq4, hq2_nn]
          change bulkForbAtilde F x0 q.1 q.2 ≤ _
          rw [← hsp.2.2.2]; unfold Fmod at hFmod_le; linarith only [hFmod_le]
        have hrhs_lim : Tendsto (fun q : (Par × ℝ) × ℝ => (1 / 4) * Z_fext q.1 q.2 ^ 2 - (1 / 2) * (q.2 * Real.log q.2)) l (𝓝 0) := by
          have h1 : Tendsto (fun q : (Par × ℝ) × ℝ => (1 / 4) * Z_fext q.1 q.2 ^ 2) l (𝓝 ((1 / 4) * z ^ 2)) :=
            tendsto_const_nhds.mul (hl_z.pow 2)
          have h2 : Tendsto (fun q : (Par × ℝ) × ℝ => (1 / 2) * (q.2 * Real.log q.2)) l (𝓝 ((1 / 2) * (q0.2 * Real.log q0.2))) :=
            tendsto_const_nhds.mul (Real.continuous_mul_log.continuousAt.tendsto.comp hu_lim)
          simpa only [hz0, ← h0, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero] using h1.sub h2
        have hle0 : Atilde q0.1 q0.2 ≤ 0 := le_of_tendsto_of_tendsto hA_lim hrhs_lim hle_ev
        have hge : c_A0 ≤ Atilde q0.1 0 := hA0_lb q0.1 hq0.1.1
        rw [← h0] at hle0; linarith only [hle0, hge, hcA0_pos]
      · have h1 : 2 * Real.sqrt q0.2 ≤ z := by
          have hsq : (2 * Real.sqrt q0.2) ^ 2 = 4 * q0.2 := by rw [mul_pow, Real.sq_sqrt hpos.le]; ring
          nlinarith only [hz_sq_ge, hsq, hz_nn, Real.sqrt_nonneg q0.2]
        exact lt_of_lt_of_le (by positivity) h1
    have hFt_lim : Tendsto (fun q : (Par × ℝ) × ℝ => Ftilde q.2 (Z_fext q.1 q.2)) l (𝓝 (Ftilde q0.2 z)) := by
      unfold Ftilde
      have hrad_lim : Tendsto (fun q : (Par × ℝ) × ℝ => Real.sqrt (Z_fext q.1 q.2 ^ 2 - 4 * q.2)) l
          (𝓝 (Real.sqrt (z ^ 2 - 4 * q0.2))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp ((hl_z.pow 2).sub (tendsto_const_nhds.mul hu_lim))
      have hlog_lim : Tendsto (fun q : (Par × ℝ) × ℝ =>
          Real.log (Z_fext q.1 q.2 + Real.sqrt (Z_fext q.1 q.2 ^ 2 - 4 * q.2))) l
          (𝓝 (Real.log (z + Real.sqrt (z ^ 2 - 4 * q0.2)))) :=
        (Real.continuousAt_log (by
          have : 0 ≤ Real.sqrt (z ^ 2 - 4 * q0.2) := Real.sqrt_nonneg _
          positivity)).tendsto.comp (hl_z.add hrad_lim)
      exact (((hl_z.div_const 4).mul hrad_lim).sub (hu_lim.mul hlog_lim)).add (hu_lim.mul tendsto_const_nhds)
    have hFeq : Ftilde q0.2 z = Atilde q0.1 q0.2 :=
      tendsto_nhds_unique hFt_lim (hA_lim.congr' (by filter_upwards [hl_S] with q hq; exact (hZfext_spec q hq).2.2.2.symm))
    have hFmod_eq : Fmod q0.2 z = Fmod q0.2 (Z_fext q0.1 q0.2) := by
      unfold Fmod; rw [hFeq, (hZfext_spec q0 hq0).2.2.2]
    have hult : q0.2 < F.uMinus q0.1.1 q0.1.2 := by linarith [hq0.2, show ucut q0.1 = F.uMinus q0.1.1 q0.1.2 - x0 / 3 from rfl]
    have hAF := bulkAF_pos hhyp hreg hband hgeom hoverlap hq0.1.1.1.1 hq0.1.1.1.2 hq0_nn hult
    have ⟨hZ0_gt, hFmod_Z0⟩ := bulkEps_mul_bulkWeberY_forb (hε_sq q0.1 hq0.1.1) hq0_nn hult hAF
    rw [← hZfext_pos q0.1 hq0.1.1 q0.2 ⟨hq0_nn, hq0.2⟩] at hZ0_gt hFmod_Z0
    have hFmod_pos : 0 < Fmod q0.2 z := by rw [hFmod_eq, hFmod_Z0]; exact hAF
    have hz_ge : 2 * Real.sqrt q0.2 ≤ z := by
      have hsq : (2 * Real.sqrt q0.2) ^ 2 = 4 * q0.2 := by rw [mul_pow, Real.sq_sqrt hq0_nn]; ring
      nlinarith only [hz_sq_ge, hsq, hz_nn, Real.sqrt_nonneg q0.2]
    have hz_gt : 2 * Real.sqrt q0.2 < z := by
      rcases hz_ge.eq_or_lt with heq | hgt
      · rw [← heq, Fmod_diag hq0_nn] at hFmod_pos; linarith
      · exact hgt
    exact (existsUnique_Fmod_eq hq0_nn hAF).unique ⟨hz_gt, hFmod_eq.trans hFmod_Z0⟩ ⟨hZ0_gt, hFmod_Z0⟩

/-- Steps 5–6 of the forbidden away-from-turn analysis: extend `bulkEps * bulkWeberY` past `u = 0`
to a jointly continuous solution `Z_fext` of `Ftilde u (Z_fext p u) = bulkForbAtilde F x0 p u` on
`S_fext' := { q ∈ P_forb ×ˢ Icc (-εL') (c + σ) | q.2 ≤ u_- - x0 / 3 }`. -/
private lemma bulk_forb_Zext_exists {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ x0 εL : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hx0_pos : 0 < x0) (hεL_pos : 0 < εL)
    (hPf_ne : ({p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2}).Nonempty)
    (hε_pm : ∀ p ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2},
      bulkEps F p.1 p.2 = 1 ∨ bulkEps F p.1 p.2 = -1)
    (hAtilde_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkForbAtilde F x0 q.1 q.2)
      {q | q ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2} ×ˢ Icc (-εL) (c + σ) ∧
        q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3})
    (hAtilde_eq : ∀ p ∈ {p : Par × ℝ | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2},
      ∀ u ∈ Icc 0 (F.uMinus p.1 p.2 - x0 / 3),
        Ftilde u (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) = bulkForbAtilde F x0 p u) :
    let P_forb : Set (Par × ℝ) := {p | p ∈ K ×ˢ Icc Jlo Jhi ∧ x0 / 2 ≤ F.uMinus p.1 p.2}
    ∃ (εL' z_hi : ℝ) (Z_fext : Par × ℝ → ℝ → ℝ),
      0 < εL' ∧ εL' ≤ εL ∧ 0 < z_hi ∧
      (∀ q ∈ {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3},
        0 < Z_fext q.1 q.2 ∧ 4 * q.2 < Z_fext q.1 q.2 ^ 2 ∧
        Z_fext q.1 q.2 ≤ z_hi ∧ Ftilde q.2 (Z_fext q.1 q.2) = bulkForbAtilde F x0 q.1 q.2) ∧
      (∀ p ∈ P_forb, ∀ u ∈ Icc 0 (F.uMinus p.1 p.2 - x0 / 3),
        Z_fext p u = bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) ∧
      ContinuousOn (fun q : (Par × ℝ) × ℝ => Z_fext q.1 q.2)
        {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 3} := by
  obtain ⟨εL', c_A0, z_lo, z_hi, Z_fext, hεL'_pos, hεL'_le, hcA0_pos, hzlo_pos, hzhi_gt,
      hA0_lb, hZfext_spec, hZfext_pos, hZfext_neg_mem⟩ :=
    bulk_forb_Zext_build hK hhyp hreg hband hgeom hoverlap hx0_pos hεL_pos hPf_ne hε_pm hAtilde_c hAtilde_eq
  exact ⟨εL', z_hi, Z_fext, hεL'_pos, hεL'_le, lt_trans hzlo_pos hzhi_gt, hZfext_spec, hZfext_pos,
    bulk_forb_Zext_cont hhyp hreg hband hgeom hoverlap hx0_pos hεL'_le hcA0_pos hzlo_pos hzhi_gt
      hε_pm hAtilde_c hA0_lb hZfext_spec hZfext_pos hZfext_neg_mem⟩

set_option maxHeartbeats 400000 in
/-- Step 7 of the forbidden away-from-turn analysis: joint continuity of `bulkWeberY`, uniform
lower bound `cH3 ≤ (4 u - Y^2) / (u - u_-)`, and uniform `C^3` local extensions on `S_forb`. -/
private lemma bulk_forb_away_reg {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ x0 : ℝ}
    {η : Par × ℝ → ℝ → ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hx0_pos : 0 < x0) (_hx0_lt : x0 < min ((c + σ) / 32) (σ / 2))
    (hglue : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), |u - F.uMinus μ X| < x0 →
      bulkWeberY F μ X u = 2 * bulkRho F μ X + (u - F.uMinus μ X) * η (μ, X) (u - F.uMinus μ X))
    (hη_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => η q.1 q.2) ((K ×ˢ Icc Jlo Jhi) ×ˢ Ioo (-x0) x0)) :
    let P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi
    let S_forb : Set ((Par × ℝ) × ℝ) := {q | q ∈ P ×ˢ Icc 0 (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 2}
    ∃ cH3 M_forb : ℝ, 0 < cH3 ∧ 0 ≤ M_forb ∧
      ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkWeberY F q.1.1 q.1.2 q.2) S_forb ∧
      (∀ q ∈ S_forb, cH3 ≤ (4 * q.2 - bulkWeberY F q.1.1 q.1.2 q.2 ^ 2) / (q.2 - F.uMinus q.1.1 q.1.2)) ∧
      (∀ q ∈ S_forb, ∃ g : ℝ → ℝ,
        bulkWeberY F q.1.1 q.1.2 =ᶠ[𝓝[Icc 0 (c + σ)] q.2] g ∧
        ContDiffAt ℝ 3 g q.2 ∧
        ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), |iteratedDeriv k g q.2| ≤ M_forb) := by
  intro P S_forb
  have hP_comp : IsCompact P := hK.prod isCompact_Icc
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have hctop_pos : 0 < c + σ := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hum_c : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) P :=
    bulk_uMinus_continuousOn hhyp hreg2 hband hgeom hoverlap
  let P_forb : Set (Par × ℝ) := {p | p ∈ P ∧ x0 / 2 ≤ F.uMinus p.1 p.2}
  rcases P_forb.eq_empty_or_nonempty with hPf_emp | hPf_ne
  · have hS_emp : S_forb = ∅ := by
      ext q; simp only [S_forb, mem_ofPred_eq, mem_prod, mem_empty_iff_false, iff_false]
      rintro ⟨⟨hp, h0, _⟩, hle⟩
      have hpf : q.1 ∈ P_forb := ⟨hp, by linarith⟩
      exact Set.eq_empty_iff_forall_notMem.mp hPf_emp q.1 hpf
    exact ⟨1, 0, one_pos, le_rfl, by rw [hS_emp]; exact continuousOn_empty _,
      fun q hq => False.elim (by rw [hS_emp] at hq; exact hq),
      fun q hq => False.elim (by rw [hS_emp] at hq; exact hq)⟩
  obtain ⟨εL, hεL_pos, hεL_le, hε_pm, hε_c, hqEps_c, hqEps_pos, hAtilde_c, hAtilde_eq⟩ :=
    bulk_forb_Atilde_setup hK hhyp hreg hband hgeom hoverlap hx0_pos hglue hη_c
  obtain ⟨εL', z_hi, Z_fext, hεL'_pos, hεL'_le, hzhi_pos, hZfext_spec, hZfext_pos, hZfext_c⟩ :=
    bulk_forb_Zext_exists hK hhyp hreg hband hgeom hoverlap hx0_pos hεL_pos hPf_ne hε_pm hAtilde_c hAtilde_eq
  let a : ℝ := -((c + σ) / 16)
  have ⟨_, hExt_cd, hExt_c⟩ := bulkQExt_reg (Jlo := Jlo) (Jhi := Jhi) hhyp hreg hgeom
  let qEps : Par × ℝ → ℝ → ℝ := bulkForbQ F
  let gForb : Par × ℝ → ℝ → ℝ := bulkForbG F
  let Atilde : Par × ℝ → ℝ → ℝ := bulkForbAtilde F x0
  let ucut : Par × ℝ → ℝ := fun p => F.uMinus p.1 p.2 - x0 / 3
  let S_fext' : Set ((Par × ℝ) × ℝ) := {q | q ∈ P_forb ×ˢ Icc (-εL') (c + σ) ∧ q.2 ≤ ucut q.1}
  have hε_sq : ∀ p ∈ P_forb, bulkEps F p.1 p.2 ^ 2 = 1 := fun p hp => by
    rcases hε_pm p hp with h | h <;> simp [h]
  have hucut_le : ∀ p ∈ P_forb, ucut p ≤ c + σ := fun p hp => by
    have hup := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp.1.1 hp.1.2
    simp only [ucut]; linarith [hup.2.1, hgeom.2.1, hgeom.2.2.1, hx0_pos]
  -- Step 7: Uniform lower bound `cH3` and uniform `C^3` bounds on `S_forb`!
  have hS_forb_sub : S_forb ⊆ S_fext' := fun q hq =>
    ⟨⟨⟨hq.1.1, by linarith [hq.1.2.1, hq.2]⟩, by linarith [hq.1.2.1], hq.1.2.2⟩,
      by simp only [ucut]; linarith [hq.2]⟩
  have hS_forb_comp : IsCompact S_forb := by
    have hDom : IsCompact (P ×ˢ Icc 0 (c + σ)) := hP_comp.prod isCompact_Icc
    have : CompactSpace ↑(P ×ˢ Icc 0 (c + σ)) := isCompact_iff_compactSpace.mp hDom
    have hcl : IsClosed {q : ↑(P ×ˢ Icc 0 (c + σ)) | q.1.2 ≤ F.uMinus q.1.1.1 q.1.1.2 - x0 / 2} :=
      isClosed_le (continuous_snd.comp continuous_subtype_val)
        (((hum_c.comp continuous_fst.continuousOn
          (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ P ×ˢ Icc 0 (c + σ)) => hq.1)).sub continuousOn_const).domRestrict)
    have heq : S_forb = Subtype.val '' {q : ↑(P ×ˢ Icc 0 (c + σ)) | q.1.2 ≤ F.uMinus q.1.1.1 q.1.1.2 - x0 / 2} := by
      ext q; simp only [S_forb, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]; tauto
    rw [heq]; exact hcl.isCompact.image continuous_subtype_val
  rcases S_forb.eq_empty_or_nonempty with hSf_emp | hSf_ne
  · exact ⟨1, 0, one_pos, le_rfl, by rw [hSf_emp]; exact continuousOn_empty _,
      fun q hq => False.elim (by rw [hSf_emp] at hq; exact hq),
      fun q hq => False.elim (by rw [hSf_emp] at hq; exact hq)⟩
  have hY_eq_εZ : ∀ q ∈ S_forb, bulkWeberY F q.1.1 q.1.2 q.2 = bulkEps F q.1.1 q.1.2 * Z_fext q.1 q.2 := by
    intro q hq
    have hZeq := hZfext_pos q.1 (hS_forb_sub hq).1.1 q.2 ⟨hq.1.2.1, (hS_forb_sub hq).2⟩
    rw [hZeq, ← mul_assoc, ← sq, hε_sq q.1 (hS_forb_sub hq).1.1, one_mul]
  have hY_c_forb : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkWeberY F q.1.1 q.1.2 q.2) S_forb := by
    refine ((hε_c.comp continuous_fst.continuousOn (fun q hq => (hS_forb_sub hq).1.1)).mul
      (hZfext_c.mono hS_forb_sub)).congr fun q hq => hY_eq_εZ q hq
  have hHz_c : ContinuousOn (fun q : (Par × ℝ) × ℝ =>
      (4 * q.2 - bulkWeberY F q.1.1 q.1.2 q.2 ^ 2) / (q.2 - F.uMinus q.1.1 q.1.2)) S_forb := by
    refine ((continuousOn_const.mul continuousOn_snd).sub (hY_c_forb.pow 2)).div
      (continuousOn_snd.sub (hum_c.comp continuous_fst.continuousOn (fun q hq => hq.1.1))) ?_
    intro q hq; exact (by linarith [hq.2] : q.2 - F.uMinus q.1.1 q.1.2 < 0).ne
  obtain ⟨qH, hqH, hmin_H⟩ := hS_forb_comp.exists_isMinOn hSf_ne hHz_c
  let cH3 : ℝ := (4 * qH.2 - bulkWeberY F qH.1.1 qH.1.2 qH.2 ^ 2) / (qH.2 - F.uMinus qH.1.1 qH.1.2)
  have hcH3_pos : 0 < cH3 := by
    have hsp := hZfext_spec qH (hS_forb_sub hqH)
    have hYsq : bulkWeberY F qH.1.1 qH.1.2 qH.2 ^ 2 = Z_fext qH.1 qH.2 ^ 2 := by
      rw [hY_eq_εZ qH hqH, mul_pow, hε_sq qH.1 (hS_forb_sub hqH).1.1, one_mul]
    have hnum : 4 * qH.2 - bulkWeberY F qH.1.1 qH.1.2 qH.2 ^ 2 < 0 := by rw [hYsq]; linarith [hsp.2.1]
    have hden : qH.2 - F.uMinus qH.1.1 qH.1.2 < 0 := by linarith [hqH.2]
    exact div_pos_of_neg_of_neg hnum hden
  have hcH3_lb : ∀ q ∈ S_forb, cH3 ≤ (4 * q.2 - bulkWeberY F q.1.1 q.1.2 q.2 ^ 2) / (q.2 - F.uMinus q.1.1 q.1.2) :=
    fun q hq => isMinOn_iff.mp hmin_H q hq
  -- Uniform `C^3` bounds via `implicit_deriv_bounds_three` on `Ftilde u (Z_fext p u) = Atilde p u`!
  let U_F : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ 4 * p.1 < p.2 ^ 2}
  have hUF_open : IsOpen U_F :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ => 4 * p.1)
        (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 ^ 2))
  let K_F : Set (ℝ × ℝ) := (fun q : (Par × ℝ) × ℝ => (q.2, Z_fext q.1 q.2)) '' S_forb
  have hKF_comp : IsCompact K_F := hS_forb_comp.image_of_continuousOn (continuousOn_snd.prodMk (hZfext_c.mono hS_forb_sub))
  have hKF_sub : K_F ⊆ U_F := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(hZfext_spec q (hS_forb_sub hq)).1, (hZfext_spec q (hS_forb_sub hq)).2.1⟩
  obtain ⟨M_F, hMF_nn, hMF_bd⟩ := exists_uniform_iteratedFDeriv_bound_2d hUF_open hKF_comp hKF_sub Ftilde_contDiffOn3
  have h4_lb : ∀ q ∈ S_forb, cH3 * (x0 / 2) ≤ Z_fext q.1 q.2 ^ 2 - 4 * q.2 := by
    intro q hq
    have h1 := hcH3_lb q hq
    have hYsq : bulkWeberY F q.1.1 q.1.2 q.2 ^ 2 = Z_fext q.1 q.2 ^ 2 := by
      rw [hY_eq_εZ q hq, mul_pow, hε_sq q.1 (hS_forb_sub hq).1.1, one_mul]
    rw [hYsq] at h1
    have hrew : (4 * q.2 - Z_fext q.1 q.2 ^ 2) / (q.2 - F.uMinus q.1.1 q.1.2) =
        (Z_fext q.1 q.2 ^ 2 - 4 * q.2) / (F.uMinus q.1.1 q.1.2 - q.2) := by
      have hne : q.2 - F.uMinus q.1.1 q.1.2 ≠ 0 := (by linarith [hq.2] : q.2 - F.uMinus q.1.1 q.1.2 < 0).ne
      have hne' : F.uMinus q.1.1 q.1.2 - q.2 ≠ 0 := by linarith [hq.2]
      field_simp; ring
    rw [hrew, le_div_iff₀ (by linarith [hq.2] : 0 < F.uMinus q.1.1 q.1.2 - q.2)] at h1
    nlinarith only [h1, hq.2, hcH3_pos]
  let c_F : ℝ := (1 / 2) * Real.sqrt (cH3 * (x0 / 2))
  have hcF_pos : 0 < c_F := by positivity
  -- Uniform `C^3` bounds on `Atilde` (i.e. `C^2` bounds on `gForb = L_forb (u, qEps u)`) at `S_forb`!
  let K_g : Set (ℝ × ℝ) := (fun q : (Par × ℝ) × ℝ => (q.2, qEps q.1 q.2)) '' S_forb
  have hKg_comp : IsCompact K_g := hS_forb_comp.image_of_continuousOn
    (continuousOn_snd.prodMk (hqEps_c.mono fun q hq => ⟨(hS_forb_sub hq).1.1, by linarith [hq.1.2.1, hctop_pos], hq.1.2.2⟩))
  have hKg_sub : K_g ⊆ U_F := by
    rintro _ ⟨q, hq, rfl⟩
    exact hqEps_pos q.1 (hS_forb_sub hq).1.1 q.2 ⟨by linarith [hq.1.2.1], (hS_forb_sub hq).2⟩
  obtain ⟨M_gL, hMgL_nn, hMgL_bd⟩ := exists_uniform_iteratedFDeriv_bound_2d hUF_open hKg_comp hKg_sub
    log_add_sqrt_sub_four_contDiffOn3
  -- Uniform bound `M_q` on `|iteratedDerivWithin k (bulkQExt) (Icc a (c+σ)) u|` for `k ∈ {1,2,3}` on `S_forb`
  have hMq_ex : ∃ M_q : ℝ, 0 ≤ M_q ∧ ∀ k ∈ ({1, 2, 3} : Finset ℕ), ∀ q ∈ S_forb,
      |iteratedDerivWithin k (bulkQExt F q.1.1 q.1.2) (Icc a (c + σ)) q.2| ≤ M_q := by
    have hsub : S_forb ⊆ P ×ˢ Icc a (c + σ) := fun q hq => ⟨hq.1.1, by simp only [a]; linarith [hq.1.2.1], hq.1.2.2⟩
    have hk : ∀ k ≤ 3, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ q ∈ S_forb,
        |iteratedDerivWithin k (bulkQExt F q.1.1 q.1.2) (Icc a (c + σ)) q.2| ≤ Ck := by
      intro k hk
      obtain ⟨q0, _, hmax⟩ := hS_forb_comp.exists_isMaxOn hSf_ne ((hExt_c k (by omega)).mono hsub).abs
      exact ⟨|iteratedDerivWithin k (bulkQExt F q0.1.1 q0.1.2) (Icc a (c + σ)) q0.2|,
        abs_nonneg _, fun q hq => isMaxOn_iff.mp hmax q hq⟩
    obtain ⟨C1, hC1, hb1⟩ := hk 1 (by omega)
    obtain ⟨C2, _, hb2⟩ := hk 2 (by omega)
    obtain ⟨C3, _, hb3⟩ := hk 3 (by omega)
    refine ⟨max C1 (max C2 C3), le_trans hC1 (le_max_left _ _), fun k hk q hq => ?_⟩
    fin_cases hk
    · exact (hb1 q hq).trans (le_max_left _ _)
    · exact (hb2 q hq).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact (hb3 q hq).trans (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨M_q, hMq_nn, hMq_bd⟩ := hMq_ex
  let M_R : ℝ := max (1 / 2 + M_gL) (max (M_gL * (1 + M_q)) (M_gL * (1 + M_q) ^ 2 + M_gL * M_q))
  have hMR_nn : 0 ≤ M_R := le_trans (by positivity) (le_max_left _ _)
  let B1 : ℝ := (M_R + M_F) / c_F
  have hB1_nn : 0 ≤ B1 := by positivity
  let B2 : ℝ := (M_R + M_F * (1 + B1) ^ 2) / c_F
  let B3 : ℝ := (M_R + M_F * (1 + B1) ^ 3 + 3 * M_F * (1 + B1) * B2) / c_F
  let M_forb : ℝ := max (max z_hi B1) (max B2 B3)
  have hMforb_nn : 0 ≤ M_forb := le_trans hzhi_pos.le (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨cH3, M_forb, hcH3_pos, hMforb_nn, hY_c_forb, hcH3_lb, fun q hq => ?_⟩
  let g_loc : ℝ → ℝ := fun u => bulkEps F q.1.1 q.1.2 * Z_fext q.1 u
  refine ⟨g_loc, ?_, ?_⟩
  · -- `bulkWeberY =ᶠ[𝓝[Icc 0 (c + σ)] q.2] g_loc`
    have hopen : IsOpen {v : ℝ | v < ucut q.1} := isOpen_lt continuous_id continuous_const
    have hmem : q.2 ∈ {v : ℝ | v < ucut q.1} := show q.2 < ucut q.1 by simp only [ucut]; linarith [hq.2]
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with v hv hvI
    have hZeq := hZfext_pos q.1 (hS_forb_sub hq).1.1 v ⟨hvI.1, hv.le⟩
    simp only [g_loc, hZeq]
    rw [← mul_assoc, ← sq, hε_sq q.1 (hS_forb_sub hq).1.1, one_mul]
  · -- Prove `ContDiffAt ℝ 3 (Z_fext q.1) q.2` and bounds `≤ M_forb`, then multiply by `bulkEps = ±1`!
    let I_open : Set ℝ := Ioo (-εL') (ucut q.1)
    have hq2_I : q.2 ∈ I_open := ⟨by linarith [hq.1.2.1], by simp only [ucut]; linarith [hq.2]⟩
    have hI_sub : ∀ s ∈ I_open, (q.1, s) ∈ S_fext' := fun s hs =>
      ⟨⟨(hS_forb_sub hq).1.1, hs.1.le, hs.2.le.trans (hucut_le q.1 (hS_forb_sub hq).1.1)⟩, hs.2.le⟩
    have hF_cd : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => Ftilde p.1 p.2) (q.2, Z_fext q.1 q.2) :=
      Ftilde_contDiffOn3.contDiffAt (hUF_open.mem_nhds (hKF_sub ⟨q, hq, rfl⟩))
    have hZ_contAt : ContinuousAt (Z_fext q.1) q.2 :=
      (hZfext_c.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => hI_sub s hs)).continuousAt
        (isOpen_Ioo.mem_nhds hq2_I)
    have hsol_ev : ∀ᶠ s in 𝓝 q.2, Ftilde s (Z_fext q.1 s) = Atilde q.1 s := by
      filter_upwards [isOpen_Ioo.mem_nhds hq2_I] with s hs
      exact (hZfext_spec (q.1, s) (hI_sub s hs)).2.2.2
    have hLy_lb : c_F ≤ |deriv (fun w => Ftilde q.2 w) (Z_fext q.1 q.2)| := by
      have hsp := hZfext_spec q (hS_forb_sub hq)
      rw [(hasDerivAt_Ftilde_z hsp.1 hsp.2.1).deriv, abs_of_nonneg (by positivity)]
      have hge := h4_lb q hq
      simp only [c_F]; gcongr
    -- `Atilde q.1` has derivative `-(1/2) - gForb q.1 s` on `I_open`!
    have hqEps_cd_I : ContDiffOn ℝ 4 (qEps q.1) I_open :=
      contDiffOn_const.mul ((hExt_cd q.1.1 hq.1.1.1 q.1.2 hq.1.1.2).mono fun s hs =>
        ⟨by linarith [hs.1, hεL'_le, hεL_le], hs.2.le.trans (hucut_le q.1 (hS_forb_sub hq).1.1)⟩)
    have hgForb_cd : ContDiffOn ℝ 3 (gForb q.1) I_open := by
      change ContDiffOn ℝ 3 ((fun p : ℝ × ℝ => Real.log (p.2 + Real.sqrt (p.2 ^ 2 - 4 * p.1)) - Real.log 2) ∘
        fun s => (s, qEps q.1 s)) I_open
      refine log_add_sqrt_sub_four_contDiffOn3.comp (contDiffOn_id.prodMk (hqEps_cd_I.of_le (by decide))) ?_
      intro s hs
      exact hqEps_pos q.1 (hS_forb_sub hq).1.1 s ⟨by linarith [hs.1, hεL'_le], hs.2.le⟩
    have hA_deriv : ∀ s ∈ I_open, HasDerivAt (Atilde q.1) (-(1 / 2) - gForb q.1 s) s := by
      intro s hs
      have hcont_g : ContinuousOn (gForb q.1) (Icc (-εL') (ucut q.1)) := by
        have hq_c1 : ContinuousOn (qEps q.1) (Icc (-εL') (ucut q.1)) :=
          hqEps_c.comp (continuousOn_const.prodMk continuousOn_id) fun v hv =>
            ⟨(hS_forb_sub hq).1.1, by simp only [id_eq]; linarith [hv.1, hεL'_le, hεL_le], hv.2.trans (hucut_le q.1 (hS_forb_sub hq).1.1)⟩
        refine log_add_sqrt_sub_four_contDiffOn3.continuousOn.comp (continuousOn_id.prodMk hq_c1) ?_
        intro v hv; exact hqEps_pos q.1 (hS_forb_sub hq).1.1 v ⟨by linarith [hv.1, hεL'_le], hv.2⟩
      have hint_s : IntervalIntegrable (gForb q.1) volume s (ucut q.1) :=
        (hcont_g.mono (Icc_subset_Icc hs.1.le le_rfl)).intervalIntegrable_of_Icc hs.2.le
      have hd_int : HasDerivAt (fun v => ∫ w in v..(ucut q.1), gForb q.1 w) (-gForb q.1 s) s := by
        have hrew : (fun v => ∫ w in v..(ucut q.1), gForb q.1 w) = fun v => -(∫ w in (ucut q.1)..v, gForb q.1 w) := by
          ext v; exact intervalIntegral.integral_symm (ucut q.1) v
        rw [hrew]
        exact (intervalIntegral.integral_hasDerivAt_right hint_s.symm
          ((hgForb_cd.continuousOn).stronglyMeasurableAtFilter isOpen_Ioo s hs)
          ((hgForb_cd.continuousOn).continuousAt (isOpen_Ioo.mem_nhds hs))).neg
      have hd_lin : HasDerivAt (fun v =>
          Fmod (ucut q.1) (bulkEps F q.1.1 q.1.2 * bulkWeberY F q.1.1 q.1.2 (ucut q.1)) -
          (1 / 2) * (ucut q.1 * Real.log (ucut q.1)) + (1 / 2) * (ucut q.1 - v)) (-(1 / 2)) s := by
        have h := (hasDerivAt_const s (Fmod (ucut q.1) (bulkEps F q.1.1 q.1.2 * bulkWeberY F q.1.1 q.1.2 (ucut q.1)) -
          (1 / 2) * (ucut q.1 * Real.log (ucut q.1)))).add
          (((hasDerivAt_const s (ucut q.1)).sub (hasDerivAt_id' s)).const_mul (1 / 2))
        refine h.congr_deriv ?_; ring
      exact (hd_lin.add hd_int).congr_deriv (by ring)
    have hA_cd : ContDiffAt ℝ 3 (Atilde q.1) q.2 := by
      have hcd_on : ContDiffOn ℝ 3 (Atilde q.1) I_open := by
        rw [show (3 : WithTop ℕ∞) = (2 : ℕ∞) + 1 by rfl, contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
        refine ⟨fun s hs => (hA_deriv s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
        refine ((contDiffOn_const (c := -(1 / 2 : ℝ))).sub (hgForb_cd.of_le (by decide))).congr fun s hs => ?_
        rw [derivWithin_of_isOpen isOpen_Ioo hs, (hA_deriv s hs).deriv]
      exact hcd_on.contDiffAt (isOpen_Ioo.mem_nhds hq2_I)
    have hA_bd : ∀ k ∈ ({1, 2, 3} : Finset ℕ), |iteratedDeriv k (Atilde q.1) q.2| ≤ M_R := by
      have hdev : deriv (Atilde q.1) =ᶠ[𝓝 q.2] fun s => -(1 / 2) - gForb q.1 s := by
        filter_upwards [isOpen_Ioo.mem_nhds hq2_I] with s hs
        exact (hA_deriv s hs).deriv
      have hqEps_cd_at : ContDiffAt ℝ 3 (qEps q.1) q.2 :=
        (hqEps_cd_I.of_le (by decide)).contDiffAt (isOpen_Ioo.mem_nhds hq2_I)
      have hqEps_bd_at : ∀ j ∈ ({1, 2, 3} : Finset ℕ), |iteratedDeriv j (qEps q.1) q.2| ≤ M_q := by
        intro j hj
        have hq2_ioo : q.2 ∈ Ioo a (c + σ) := ⟨by simp only [a]; linarith [hq.1.2.1], by linarith [hq.2, hucut_le q.1 (hS_forb_sub hq).1.1, show ucut q.1 = F.uMinus q.1.1 q.1.2 - x0 / 3 from rfl]⟩
        have heq_iter : ∀ n : ℕ, ∀ v ∈ Ioo a (c + σ),
            iteratedDeriv n (bulkQExt F q.1.1 q.1.2) v =
              iteratedDerivWithin n (bulkQExt F q.1.1 q.1.2) (Icc a (c + σ)) v := by
          intro n
          induction n with
          | zero => intro v _; simp [iteratedDeriv_zero, iteratedDerivWithin_zero]
          | succ m ih =>
            intro v hv
            rw [iteratedDeriv_succ, iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Icc_mem_nhds hv.1 hv.2)]
            exact Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hv) ih)
        have hconst_mul : iteratedDeriv j (qEps q.1) q.2 = bulkEps F q.1.1 q.1.2 * iteratedDeriv j (bulkQExt F q.1.1 q.1.2) q.2 := by
          change iteratedDeriv j (fun x => bulkEps F q.1.1 q.1.2 * bulkQExt F q.1.1 q.1.2 x) q.2 = _
          exact iteratedDeriv_const_mul_field (n := j) (x := q.2) (bulkEps F q.1.1 q.1.2) (bulkQExt F q.1.1 q.1.2)
        rw [hconst_mul, abs_mul]
        rcases hε_pm q.1 (hS_forb_sub hq).1.1 with hε | hε <;> simp only [hε, abs_one, abs_neg, one_mul]
        · rw [heq_iter j q.2 hq2_ioo]; exact hMq_bd j hj q hq
        · rw [heq_iter j q.2 hq2_ioo]; exact hMq_bd j hj q hq
      have ⟨hgb1, hgb2, _⟩ := comp3_deriv_bounds
        (log_add_sqrt_sub_four_contDiffOn3.contDiffAt (hUF_open.mem_nhds (hKg_sub ⟨q, hq, rfl⟩)))
        hqEps_cd_at (fun j hj => hMgL_bd j (by fin_cases hj <;> omega) _ ⟨q, hq, rfl⟩) hqEps_bd_at
      intro k hk
      fin_cases hk
      · rw [iteratedDeriv_one, hdev.self_of_nhds]
        have hg0 : |gForb q.1 q.2| ≤ M_gL := by
          have := hMgL_bd 0 (by omega) _ ⟨q, hq, rfl⟩
          simpa only [gForb, bulkForbG, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this
        have htri : |-(1 / 2) - gForb q.1 q.2| ≤ 1 / 2 + |gForb q.1 q.2| := by
          have := abs_sub (-(1 / 2 : ℝ)) (gForb q.1 q.2)
          simpa [abs_neg] using this
        exact (htri.trans (by linarith)).trans (le_max_left _ _)
      · rw [iteratedDeriv_succ, iteratedDeriv_one, hdev.deriv_eq]
        have hd_sub : deriv (fun s => -(1 / 2) - gForb q.1 s) q.2 = -deriv (gForb q.1) q.2 := by
          have hdg := ((hgForb_cd.differentiableOn (by decide) q.2 hq2_I).differentiableAt (isOpen_Ioo.mem_nhds hq2_I)).hasDerivAt
          have h : HasDerivAt (fun s => -(1 / 2) - gForb q.1 s) (-deriv (gForb q.1) q.2) q.2 := by
            simpa only [zero_sub] using (hasDerivAt_const q.2 (-(1 / 2 : ℝ))).fun_sub hdg
          exact h.deriv
        rw [hd_sub, abs_neg]
        exact hgb1.trans (le_trans (le_max_left _ _) (le_max_right _ _))
      · rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hdev.deriv.deriv_eq]
        have hdev2 : deriv (fun s => -(1 / 2) - gForb q.1 s) =ᶠ[𝓝 q.2] fun s => -deriv (gForb q.1) s := by
          filter_upwards [isOpen_Ioo.mem_nhds hq2_I] with s hs
          have hdg := ((hgForb_cd.differentiableOn (by decide) s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
          have h : HasDerivAt (fun v => -(1 / 2) - gForb q.1 v) (-deriv (gForb q.1) s) s := by
            simpa only [zero_sub] using (hasDerivAt_const s (-(1 / 2 : ℝ))).fun_sub hdg
          exact h.deriv
        have hd_g' : DifferentiableAt ℝ (deriv (gForb q.1)) q.2 := by
          have h1 : ContDiffOn ℝ 2 (derivWithin (gForb q.1) I_open) I_open :=
            hgForb_cd.derivWithin isOpen_Ioo.uniqueDiffOn (by decide)
          have h2 : ContDiffAt ℝ 2 (deriv (gForb q.1)) q.2 :=
            (h1.contDiffAt (isOpen_Ioo.mem_nhds hq2_I)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hq2_I) fun s hs =>
                (derivWithin_of_isOpen isOpen_Ioo hs).symm)
          exact h2.differentiableAt (by decide)
        have hneg : deriv (fun s => -deriv (gForb q.1) s) q.2 = -deriv (deriv (gForb q.1)) q.2 :=
          hd_g'.hasDerivAt.neg.deriv
        rw [hdev2.deriv_eq, hneg, abs_neg]
        rw [show deriv (deriv (gForb q.1)) q.2 = iteratedDeriv 2 (gForb q.1) q.2 by rw [iteratedDeriv_succ, iteratedDeriv_one]]
        exact hgb2.trans (le_trans (le_max_right _ _) (le_max_right _ _))
    have ⟨hcd_at, hd1, hd2, hd3⟩ := implicit_deriv_bounds_three hcF_pos hF_cd hA_cd rfl hZ_contAt hsol_ev hLy_lb
      (fun j hj => hMF_bd j (by fin_cases hj <;> omega) _ ⟨q, hq, rfl⟩) hA_bd
    have hd2' : |iteratedDeriv 2 (Z_fext q.1) q.2| ≤ B2 := by
      refine hd2.trans (div_le_div_of_nonneg_right ?_ hcF_pos.le)
      have hsq : (1 + |deriv (Z_fext q.1) q.2|) ^ 2 ≤ (1 + B1) ^ 2 := by
        nlinarith only [hd1, abs_nonneg (deriv (Z_fext q.1) q.2), hB1_nn]
      nlinarith only [hMF_nn, hsq]
    have hd3' : |iteratedDeriv 3 (Z_fext q.1) q.2| ≤ B3 := by
      refine hd3.trans (div_le_div_of_nonneg_right ?_ hcF_pos.le)
      have hcu : (1 + |deriv (Z_fext q.1) q.2|) ^ 3 ≤ (1 + B1) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hd1]) 3
      have hm1 : M_F * (1 + |deriv (Z_fext q.1) q.2|) ^ 3 ≤ M_F * (1 + B1) ^ 3 :=
        mul_le_mul_of_nonneg_left hcu hMF_nn
      have hm2 : 3 * M_F * (1 + |deriv (Z_fext q.1) q.2|) * |iteratedDeriv 2 (Z_fext q.1) q.2| ≤
          3 * M_F * (1 + B1) * B2 := by
        have h12 : (1 + |deriv (Z_fext q.1) q.2|) * |iteratedDeriv 2 (Z_fext q.1) q.2| ≤ (1 + B1) * B2 :=
          mul_le_mul (by linarith only [hd1]) hd2' (abs_nonneg _) (by positivity)
        nlinarith only [hMF_nn, h12]
      linarith only [hm1, hm2]
    refine ⟨contDiffAt_const.mul hcd_at, fun k hk => ?_⟩
    have hcm : iteratedDeriv k g_loc q.2 = bulkEps F q.1.1 q.1.2 * iteratedDeriv k (Z_fext q.1) q.2 := by
      simpa only [g_loc] using iteratedDeriv_const_mul_field (n := k) (x := q.2) (bulkEps F q.1.1 q.1.2) (Z_fext q.1)
    rw [hcm, abs_mul]
    have habs_ε : |bulkEps F q.1.1 q.1.2| = 1 := by
      rcases hε_pm q.1 (hS_forb_sub hq).1.1 with h | h <;> simp [h]
    rw [habs_ε, one_mul]
    fin_cases hk
    · rw [iteratedDeriv_zero]
      have hsp := hZfext_spec q (hS_forb_sub hq)
      rw [abs_of_pos hsp.1]
      exact hsp.2.2.1.trans (le_trans (le_max_left _ _) (le_max_left _ _))
    · rw [iteratedDeriv_one]; exact hd1.trans (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact hd2'.trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact hd3'.trans (le_trans (le_max_right _ _) (le_max_right _ _))

/-! ### 4. Headline theorem: global bulk Weber–Langer coordinate through the hard-edge collision -/

/-- **WP3b headline theorem (`prop:cha-halfrow`, `lem:cha-weber-coord`, `eq:tha-matchF`,
`eq:tha-matchO`, `eq:smo-SWC.15`, `lem:smo-budget` (b)).**

Under the standing hypotheses of a bulk block `K × [Jlo, Jhi]` with `C^4` principal symbols
(`PrincipalReg F K 4`) and overlap `[c', c]` strictly inside `(u_- + σ, u_+ - σ)` (allowing the
hard-edge collision `X = B_0(0)`, i.e. `u_-(X) = 0`, inside `[Jlo, Jhi]`), the global Weber–Langer
coordinate `Y := bulkWeberY F` and turning-point factor `Hz := bulkWeberHz F` discharge all
coordinate fields of `BulkWeberCore`:
- `turn_eq`: `4 u - Y^2 = (u - u_-) Hz` on `[0, c + σ]`,
- `Hz_lb`: `cH ≤ Hz` uniformly on `K × [Jlo, Jhi] × [0, c + σ]` for some `cH > 0`,
- `matchF`: exact forbidden-collar action identity (`eq:tha-matchF`) on `[0, u_-]`,
- `matchO`: exact oscillatory action identity (`eq:tha-matchO`) on `[u_-, c + σ]`,
- `Y_bound`: uniform `C^0` bound `|Y| ≤ CY`,
together with:
- joint continuity of `(μ, X, u) ↦ Y μ X u` on `(K × [Jlo, Jhi]) × [0, c + σ]`,
- `ContDiffOn ℝ 3 (Y μ X) (Icc 0 (c + σ))` with uniform derivative bounds `|iteratedDerivWithin k (Y μ X) (Icc 0 (c + σ)) u| ≤ M_Y` for `k ≤ 3`. -/
theorem exists_bulk_weber_coord {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) :
    ∃ (cH CY M_Y : ℝ), 0 < cH ∧ 0 ≤ M_Y ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ),
        4 * u - bulkWeberY F μ X u ^ 2 = (u - F.uMinus μ X) * bulkWeberHz F μ X u) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), cH ≤ bulkWeberHz F μ X u) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (F.uMinus μ X),
        (∫ v in u..(bulkWeberY F μ X u ^ 2 / 4), arccoshR (|bulkWeberY F μ X u| / (2 * Real.sqrt v))) =
          ∫ v in u..(F.uMinus μ X),
            arccoshR (SignType.sign (X - F.B 0 μ 0) * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc (F.uMinus μ X) (c + σ),
        (∫ t in (bulkWeberY F μ X u)..(2 * Real.sqrt u), Real.sqrt (u - t ^ 2 / 4)) =
          thetaL F.L (F.G 0 μ) (F.B 0 μ) X u) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), |bulkWeberY F μ X u| ≤ CY) ∧
      ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkWeberY F q.1.1 q.1.2 q.2) ((K ×ˢ Icc Jlo Jhi) ×ˢ Icc 0 (c + σ)) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ContDiffOn ℝ 3 (bulkWeberY F μ X) (Icc 0 (c + σ))) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ u ∈ Icc 0 (c + σ),
        |iteratedDerivWithin k (bulkWeberY F μ X) (Icc 0 (c + σ)) u| ≤ M_Y) := by
  let P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi
  have hP_comp : IsCompact P := hK.prod isCompact_Icc
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have hctop_pos : 0 < c + σ := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hU_Icc : UniqueDiffOn ℝ (Icc 0 (c + σ)) := uniqueDiffOn_Icc hctop_pos
  have hum_c : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) P :=
    bulk_uMinus_continuousOn hhyp hreg2 hband hgeom hoverlap
  have ⟨hpt, hrho_c, _, _, _, _⟩ := bulk_rho_and_turn_slope hK hhyp hreg hband hgeom hoverlap
  obtain ⟨CY, _, hCY_bd⟩ := bulkWeberY_bound hK hhyp hreg hband hgeom hoverlap
  obtain ⟨x0, cH1, M_turn, η, hx0_pos, hx0_lt, hcH1, hMturn_nn, hH1_lb, hη0, hglue, hη_c, hη_cd3, hη_bd3⟩ :=
    bulk_turn_local_chart hK hhyp hreg hband hgeom hoverlap
  obtain ⟨cH2, M_osc, hcH2, hMosc_nn, hY_c_osc, hcH2_lb, hosc_c3⟩ :=
    bulk_osc_away_reg hK hhyp hreg hband hgeom hoverlap hx0_pos hx0_lt
  obtain ⟨cH3, M_forb, hcH3, hMforb_nn, hY_c_forb, hcH3_lb, hforb_c3⟩ :=
    bulk_forb_away_reg hK hhyp hreg hband hgeom hoverlap hx0_pos hx0_lt hglue hη_c
  -- Uniform bound on `|bulkRho|` over `P` (for `M_Z` on the turn collar)
  have hMρ_ex : ∃ M_ρ : ℝ, 0 ≤ M_ρ ∧ ∀ p ∈ P, |bulkRho F p.1 p.2| ≤ M_ρ := by
    rcases P.eq_empty_or_nonempty with hP_emp | hP_ne
    · exact ⟨0, le_rfl, fun p hp => False.elim (Set.eq_empty_iff_forall_notMem.mp hP_emp p hp)⟩
    · obtain ⟨p0, _, hmax⟩ := hP_comp.exists_isMaxOn hP_ne hrho_c.abs
      exact ⟨|bulkRho F p0.1 p0.2|, abs_nonneg _, fun p hp => isMaxOn_iff.mp hmax p hp⟩
  obtain ⟨M_ρ, hMρ_nn, hρ_le⟩ := hMρ_ex
  let M_Z : ℝ := 2 * M_ρ + (3 + x0) * M_turn
  have hMZ_nn : 0 ≤ M_Z := by positivity
  let cH : ℝ := min cH1 (min cH2 cH3)
  let M_Y : ℝ := max M_Z (max M_osc M_forb)
  have hcH_pos : 0 < cH := lt_min hcH1 (lt_min hcH2 hcH3)
  have hMY_nn : 0 ≤ M_Y := le_trans hMZ_nn (le_max_left _ _)
  -- 1. `turn_eq`
  have hturn_eq : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ),
      4 * u - bulkWeberY F μ X u ^ 2 = (u - F.uMinus μ X) * bulkWeberHz F μ X u := by
    intro μ hμ X hX u _
    unfold bulkWeberHz
    split_ifs with h
    · rw [h, sub_self, zero_mul, bulkWeberY_at_turn hK hhyp hreg hband hgeom hoverlap hμ hX]
      have h1 := (hpt μ hμ X hX).1
      nlinarith only [h1]
    · exact (mul_div_cancel₀ _ (sub_ne_zero.mpr h)).symm
  -- 2. `Hz_lb`
  have hHz_lb : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), cH ≤ bulkWeberHz F μ X u := by
    intro μ hμ X hX u hu
    rcases lt_or_ge |u - F.uMinus μ X| x0 with hnear | hfar
    · have hge1 : cH1 ≤ bulkWeberHz F μ X u := by
        unfold bulkWeberHz
        split_ifs with h
        · rw [← hη0 μ hμ X hX]
          exact hH1_lb μ hμ X hX 0 ⟨by linarith, hx0_pos⟩
        · have hZ := hglue μ hμ X hX u hu hnear
          have hfac := turn_factor_eq (bulkRho F μ X) (u - F.uMinus μ X) (η (μ, X) (u - F.uMinus μ X))
          have hu_eq : bulkRho F μ X ^ 2 + (u - F.uMinus μ X) = u := by linarith [(hpt μ hμ X hX).1]
          rw [hu_eq, ← hZ] at hfac
          rw [hfac, mul_div_cancel_left₀ _ (sub_ne_zero.mpr h)]
          exact hH1_lb μ hμ X hX (u - F.uMinus μ X) (abs_lt.mp hnear)
      exact le_trans (min_le_left _ _) hge1
    · have hne : u ≠ F.uMinus μ X := fun h => by rw [h, sub_self, abs_zero] at hfar; linarith
      unfold bulkWeberHz; simp only [hne, ↓reduceIte]
      rcases le_or_gt (F.uMinus μ X) u with hle | hlt
      · have hosc_mem : ((μ, X), u) ∈ {q : (Par × ℝ) × ℝ | q ∈ P ×ˢ Icc 0 (c + σ) ∧ F.uMinus q.1.1 q.1.2 + x0 / 2 ≤ q.2} :=
          ⟨⟨⟨hμ, hX⟩, hu⟩, by rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hfar; linarith⟩
        exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (hcH2_lb _ hosc_mem)
      · have hforb_mem : ((μ, X), u) ∈ {q : (Par × ℝ) × ℝ | q ∈ P ×ˢ Icc 0 (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 2} :=
          ⟨⟨⟨hμ, hX⟩, hu⟩, by rw [abs_of_neg (sub_neg.mpr hlt)] at hfar; linarith⟩
        exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (hcH3_lb _ hforb_mem)
  -- 3. Joint continuity of `bulkWeberY` on `P ×ˢ Icc 0 (c + σ)`
  have hY_joint_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkWeberY F q.1.1 q.1.2 q.2) (P ×ˢ Icc 0 (c + σ)) := by
    intro q0 hq0
    rcases lt_or_ge |q0.2 - F.uMinus q0.1.1 q0.1.2| x0 with hnear | hfar
    · -- Inside the open turn collar `|u - u_-| < x0`
      let Z_loc : (Par × ℝ) × ℝ → ℝ := fun q => 2 * bulkRho F q.1.1 q.1.2 + (q.2 - F.uMinus q.1.1 q.1.2) * η q.1 (q.2 - F.uMinus q.1.1 q.1.2)
      have hdiff_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => q.2 - F.uMinus q.1.1 q.1.2) (P ×ˢ Icc 0 (c + σ)) :=
        continuousOn_snd.sub (hum_c.comp continuous_fst.continuousOn (fun q hq => hq.1))
      have hev : ∀ᶠ q in 𝓝[P ×ˢ Icc 0 (c + σ)] q0, |q.2 - F.uMinus q.1.1 q.1.2| < x0 :=
        (hdiff_c.abs q0 hq0).eventually (Iio_mem_nhds hnear)
      have hZ_c : ContinuousWithinAt Z_loc (P ×ˢ Icc 0 (c + σ)) q0 := by
        have hρ_at : ContinuousWithinAt (fun q : (Par × ℝ) × ℝ => bulkRho F q.1.1 q.1.2) (P ×ˢ Icc 0 (c + σ)) q0 :=
          (hrho_c.comp continuous_fst.continuousOn (fun (q : (Par × ℝ) × ℝ) (hq : q ∈ P ×ˢ Icc 0 (c + σ)) => hq.1)) q0 hq0
        have hη_at : ContinuousWithinAt (fun q : (Par × ℝ) × ℝ => η q.1 (q.2 - F.uMinus q.1.1 q.1.2)) (P ×ˢ Icc 0 (c + σ)) q0 := by
          have hpair : Tendsto (fun q : (Par × ℝ) × ℝ => (q.1, q.2 - F.uMinus q.1.1 q.1.2))
              (𝓝[P ×ˢ Icc 0 (c + σ)] q0) (𝓝[P ×ˢ Ioo (-x0) x0] (q0.1, q0.2 - F.uMinus q0.1.1 q0.1.2)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨(continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds (hdiff_c q0 hq0), ?_⟩
            filter_upwards [self_mem_nhdsWithin, hev] with q hq hqlt
            exact ⟨hq.1, abs_lt.mp hqlt⟩
          exact (hη_c (q0.1, q0.2 - F.uMinus q0.1.1 q0.1.2) ⟨hq0.1, abs_lt.mp hnear⟩).tendsto.comp hpair
        exact (continuousWithinAt_const.mul hρ_at).add ((hdiff_c q0 hq0).mul hη_at)
      refine hZ_c.congr_of_eventuallyEq ?_ (hglue q0.1.1 hq0.1.1 q0.1.2 hq0.1.2 q0.2 hq0.2 hnear)
      filter_upwards [self_mem_nhdsWithin, hev] with q hq hqlt
      exact hglue q.1.1 hq.1.1 q.1.2 hq.1.2 q.2 hq.2 hqlt
    · -- Away from the turning point: either `u > u_- + x0 / 2` (open in `S_osc`) or `u < u_- - x0 / 2` (open in `S_forb`)
      have hdiff_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => q.2 - F.uMinus q.1.1 q.1.2) (P ×ˢ Icc 0 (c + σ)) :=
        continuousOn_snd.sub (hum_c.comp continuous_fst.continuousOn (fun q hq => hq.1))
      rcases le_or_gt (F.uMinus q0.1.1 q0.1.2) q0.2 with hle | hlt
      · have hgt : x0 / 2 < q0.2 - F.uMinus q0.1.1 q0.1.2 := by rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hfar; linarith
        have hmem : {q : (Par × ℝ) × ℝ | q ∈ P ×ˢ Icc 0 (c + σ) ∧ F.uMinus q.1.1 q.1.2 + x0 / 2 ≤ q.2} ∈
            𝓝[P ×ˢ Icc 0 (c + σ)] q0 := by
          filter_upwards [self_mem_nhdsWithin, (hdiff_c q0 hq0).eventually (Ioi_mem_nhds hgt)] with q hq hqgt
          exact ⟨hq, by linarith⟩
        exact (hY_c_osc q0 ⟨hq0, by linarith⟩).mono_of_mem_nhdsWithin hmem
      · have hlt' : q0.2 - F.uMinus q0.1.1 q0.1.2 < -(x0 / 2) := by rw [abs_of_neg (sub_neg.mpr hlt)] at hfar; linarith
        have hmem : {q : (Par × ℝ) × ℝ | q ∈ P ×ˢ Icc 0 (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 2} ∈
            𝓝[P ×ˢ Icc 0 (c + σ)] q0 := by
          filter_upwards [self_mem_nhdsWithin, (hdiff_c q0 hq0).eventually (Iio_mem_nhds hlt')] with q hq hqlt
          exact ⟨hq, by linarith⟩
        exact (hY_c_forb q0 ⟨hq0, by linarith⟩).mono_of_mem_nhdsWithin hmem
  -- 4. `ContDiffOn ℝ 3` and uniform `C^3` derivative bounds on `Icc 0 (c + σ)`
  have hY_c3_and_bd : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ),
      ContDiffWithinAt ℝ 3 (bulkWeberY F μ X) (Icc 0 (c + σ)) u ∧
      ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), |iteratedDerivWithin k (bulkWeberY F μ X) (Icc 0 (c + σ)) u| ≤ M_Y := by
    intro μ hμ X hX u hu
    rcases lt_or_ge |u - F.uMinus μ X| x0 with hnear | hfar
    · -- Turn collar: `bulkWeberY =ᶠ[𝓝[Icc 0 (c+σ)] u] Z_loc`, where `Z_loc v = 2 ρ + (v - u_-) * η (v - u_-)`
      let ustar := F.uMinus μ X
      let Z_loc : ℝ → ℝ := fun v => 2 * bulkRho F μ X + (v - ustar) * η (μ, X) (v - ustar)
      have hfg : bulkWeberY F μ X =ᶠ[𝓝[Icc 0 (c + σ)] u] Z_loc := by
        have hopen : IsOpen {v : ℝ | |v - ustar| < x0} :=
          isOpen_lt (by fun_prop : Continuous fun v : ℝ => |v - ustar|) continuous_const
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hnear), self_mem_nhdsWithin] with v hv hvI
        exact hglue μ hμ X hX v hvI hv
      have hη_at : ContDiffAt ℝ 3 (η (μ, X)) (u - ustar) :=
        (hη_cd3 μ hμ X hX).contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hnear))
      have hZ_at : ContDiffAt ℝ 3 Z_loc u :=
        contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).mul
          (hη_at.comp u (contDiffAt_id.sub contDiffAt_const)))
      have ⟨hcd, hiter⟩ := contDiffWithinAt_and_iteratedDerivWithin_of_eventuallyEq hU_Icc hu hfg hZ_at
      refine ⟨hcd, fun k hk => ?_⟩
      rw [hiter k (by fin_cases hk <;> omega)]
      -- Compute `iteratedDeriv k Z_loc u` for `k = 0, 1, 2, 3` using `η_shift v := η (μ, X) (v - ustar)`
      let x := u - ustar
      have hx_ioo : x ∈ Ioo (-x0) x0 := abs_lt.mp hnear
      have hx_le : |x| ≤ x0 := hnear.le
      have hb0 : |η (μ, X) x| ≤ M_turn := by simpa only [iteratedDeriv_zero] using hη_bd3 μ hμ X hX 0 (by decide) x hx_ioo
      have hb1 : |deriv (η (μ, X)) x| ≤ M_turn := by simpa only [iteratedDeriv_one] using hη_bd3 μ hμ X hX 1 (by decide) x hx_ioo
      have hb2 : |iteratedDeriv 2 (η (μ, X)) x| ≤ M_turn := hη_bd3 μ hμ X hX 2 (by decide) x hx_ioo
      have hb3 : |iteratedDeriv 3 (η (μ, X)) x| ≤ M_turn := hη_bd3 μ hμ X hX 3 (by decide) x hx_ioo
      -- `iteratedDeriv k Z_loc u = (if k = 0 then 2 ρ else 0) + k * iteratedDeriv (k-1) η x + x * iteratedDeriv k η x`
      have hη_ev : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ 3 (η (μ, X)) (v - ustar) := by
        filter_upwards [(isOpen_Ioo.preimage (continuous_id.sub continuous_const)).mem_nhds hx_ioo] with v hv
        exact (hη_cd3 μ hμ X hX).contDiffAt (isOpen_Ioo.mem_nhds hv)
      have hd1_ev : deriv Z_loc =ᶠ[𝓝 u] fun v => η (μ, X) (v - ustar) + (v - ustar) * deriv (η (μ, X)) (v - ustar) := by
        filter_upwards [hη_ev] with v hv
        have hd_sub : HasDerivAt (fun w : ℝ => w - ustar) 1 v := by simpa using (hasDerivAt_id' v).sub_const ustar
        have hd_η : HasDerivAt (fun w : ℝ => η (μ, X) (w - ustar)) (deriv (η (μ, X)) (v - ustar)) v := by
          have h := (hv.differentiableAt (by decide)).hasDerivAt.comp v hd_sub
          simpa only [Function.comp_def, mul_one] using h
        have h : HasDerivAt Z_loc (0 + (1 * η (μ, X) (v - ustar) + (v - ustar) * deriv (η (μ, X)) (v - ustar))) v :=
          (hasDerivAt_const v (2 * bulkRho F μ X)).add (hd_sub.mul hd_η)
        rw [h.deriv]; ring
      have hd2_ev : deriv (deriv Z_loc) =ᶠ[𝓝 u] fun v =>
          2 * deriv (η (μ, X)) (v - ustar) + (v - ustar) * iteratedDeriv 2 (η (μ, X)) (v - ustar) := by
        filter_upwards [hd1_ev.deriv, hη_ev] with v hv_eq hv
        rw [hv_eq]
        have hd_sub : HasDerivAt (fun w : ℝ => w - ustar) 1 v := by simpa using (hasDerivAt_id' v).sub_const ustar
        have hcd1 : ContDiffAt ℝ 2 (deriv (η (μ, X))) (v - ustar) := by
          have hfd := hv.fderiv_right (m := (2 : ℕ∞)) (by norm_num)
          have heq : deriv (η (μ, X)) = fun s => fderiv ℝ (η (μ, X)) s 1 := funext fun _ => rfl
          rw [heq]; exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.of_le le_top).contDiffAt.comp (v - ustar) hfd
        have hd_η : HasDerivAt (fun w : ℝ => η (μ, X) (w - ustar)) (deriv (η (μ, X)) (v - ustar)) v := by
          have h := (hv.differentiableAt (by decide)).hasDerivAt.comp v hd_sub
          simpa only [Function.comp_def, mul_one] using h
        have hd_η1 : HasDerivAt (fun w : ℝ => deriv (η (μ, X)) (w - ustar)) (iteratedDeriv 2 (η (μ, X)) (v - ustar)) v := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          have h := (hcd1.differentiableAt (by decide)).hasDerivAt.comp v hd_sub
          simpa only [Function.comp_def, mul_one] using h
        have h : HasDerivAt (fun w : ℝ => η (μ, X) (w - ustar) + (w - ustar) * deriv (η (μ, X)) (w - ustar))
            (deriv (η (μ, X)) (v - ustar) + (1 * deriv (η (μ, X)) (v - ustar) + (v - ustar) * iteratedDeriv 2 (η (μ, X)) (v - ustar))) v :=
          hd_η.add (hd_sub.mul hd_η1)
        rw [h.deriv]; ring
      have hZ_le_MZ : |iteratedDeriv k Z_loc u| ≤ M_Z := by
        fin_cases hk
        · rw [iteratedDeriv_zero]
          have h1 := abs_add_le (2 * bulkRho F μ X) (x * η (μ, X) x)
          rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 from abs_of_pos two_pos] at h1
          have h2 : |x| * |η (μ, X) x| ≤ x0 * M_turn := mul_le_mul hx_le hb0 (abs_nonneg _) hx0_pos.le
          have hρ := hρ_le (μ, X) ⟨hμ, hX⟩
          simp only [M_Z]; nlinarith only [h1, h2, hρ, hMturn_nn]
        · rw [iteratedDeriv_one, hd1_ev.self_of_nhds]
          have h1 := abs_add_le (η (μ, X) x) (x * deriv (η (μ, X)) x)
          rw [abs_mul] at h1
          have h2 : |x| * |deriv (η (μ, X)) x| ≤ x0 * M_turn := mul_le_mul hx_le hb1 (abs_nonneg _) hx0_pos.le
          simp only [M_Z]; nlinarith only [h1, h2, hb0, hMρ_nn, hMturn_nn]
        · rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_ev.self_of_nhds]
          have h1 := abs_add_le (2 * deriv (η (μ, X)) x) (x * iteratedDeriv 2 (η (μ, X)) x)
          rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 from abs_of_pos two_pos] at h1
          have h2 : |x| * |iteratedDeriv 2 (η (μ, X)) x| ≤ x0 * M_turn := mul_le_mul hx_le hb2 (abs_nonneg _) hx0_pos.le
          simp only [M_Z]; nlinarith only [h1, h2, hb1, hMρ_nn, hMturn_nn]
        · rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2_ev.deriv_eq]
          have hd_sub : HasDerivAt (fun w : ℝ => w - ustar) 1 u := by simpa using (hasDerivAt_id' u).sub_const ustar
          have hcd1 : ContDiffAt ℝ 2 (deriv (η (μ, X))) x := by
            have hfd := hη_at.fderiv_right (m := (2 : ℕ∞)) (by norm_num)
            have heq : deriv (η (μ, X)) = fun s => fderiv ℝ (η (μ, X)) s 1 := funext fun _ => rfl
            rw [heq]; exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.of_le le_top).contDiffAt.comp x hfd
          have hcd2 : ContDiffAt ℝ 1 (iteratedDeriv 2 (η (μ, X))) x := by
            have hfd := hcd1.fderiv_right (m := (1 : ℕ∞)) (by norm_num)
            have heq : iteratedDeriv 2 (η (μ, X)) = fun s => fderiv ℝ (deriv (η (μ, X))) s 1 := by
              ext s; rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
            rw [heq]; exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.of_le le_top).contDiffAt.comp x hfd
          have hd_η1 : HasDerivAt (fun w : ℝ => deriv (η (μ, X)) (w - ustar)) (iteratedDeriv 2 (η (μ, X)) x) u := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
            have h := (hcd1.differentiableAt (by decide)).hasDerivAt.comp u hd_sub
            simpa only [Function.comp_def, mul_one] using h
          have hd_η2 : HasDerivAt (fun w : ℝ => iteratedDeriv 2 (η (μ, X)) (w - ustar)) (iteratedDeriv 3 (η (μ, X)) x) u := by
            have h := (hcd2.differentiableAt one_ne_zero).hasDerivAt.comp u hd_sub
            rw [show iteratedDeriv 3 (η (μ, X)) x = deriv (iteratedDeriv 2 (η (μ, X))) x by
              rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]]
            simpa only [Function.comp_def, mul_one] using h
          have h : HasDerivAt (fun w : ℝ => 2 * deriv (η (μ, X)) (w - ustar) + (w - ustar) * iteratedDeriv 2 (η (μ, X)) (w - ustar))
              (2 * iteratedDeriv 2 (η (μ, X)) x + (1 * iteratedDeriv 2 (η (μ, X)) x + x * iteratedDeriv 3 (η (μ, X)) x)) u :=
            (hd_η1.const_mul 2).add (hd_sub.mul hd_η2)
          rw [h.deriv]
          have heq3 : 2 * iteratedDeriv 2 (η (μ, X)) x + (1 * iteratedDeriv 2 (η (μ, X)) x + x * iteratedDeriv 3 (η (μ, X)) x) =
              3 * iteratedDeriv 2 (η (μ, X)) x + x * iteratedDeriv 3 (η (μ, X)) x := by ring
          rw [heq3]
          have h1 := abs_add_le (3 * iteratedDeriv 2 (η (μ, X)) x) (x * iteratedDeriv 3 (η (μ, X)) x)
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
          have h2 : |x| * |iteratedDeriv 3 (η (μ, X)) x| ≤ x0 * M_turn := mul_le_mul hx_le hb3 (abs_nonneg _) hx0_pos.le
          simp only [M_Z]; nlinarith only [h1, h2, hb2, hMρ_nn, hMturn_nn]
      exact hZ_le_MZ.trans (le_max_left _ _)
    · -- Away from the turning point
      rcases le_or_gt (F.uMinus μ X) u with hle | hlt
      · have hosc_mem : ((μ, X), u) ∈ {q : (Par × ℝ) × ℝ | q ∈ P ×ˢ Icc 0 (c + σ) ∧ F.uMinus q.1.1 q.1.2 + x0 / 2 ≤ q.2} :=
          ⟨⟨⟨hμ, hX⟩, hu⟩, by rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hfar; linarith⟩
        obtain ⟨g, hfg, hgcd, hgbd⟩ := hosc_c3 _ hosc_mem
        have ⟨hcd, hiter⟩ := contDiffWithinAt_and_iteratedDerivWithin_of_eventuallyEq hU_Icc hu hfg hgcd
        exact ⟨hcd, fun k hk => by
          rw [hiter k (by fin_cases hk <;> omega)]
          exact (hgbd k hk).trans (le_trans (le_max_left _ _) (le_max_right _ _))⟩
      · have hforb_mem : ((μ, X), u) ∈ {q : (Par × ℝ) × ℝ | q ∈ P ×ˢ Icc 0 (c + σ) ∧ q.2 ≤ F.uMinus q.1.1 q.1.2 - x0 / 2} :=
          ⟨⟨⟨hμ, hX⟩, hu⟩, by rw [abs_of_neg (sub_neg.mpr hlt)] at hfar; linarith⟩
        obtain ⟨g, hfg, hgcd, hgbd⟩ := hforb_c3 _ hforb_mem
        have ⟨hcd, hiter⟩ := contDiffWithinAt_and_iteratedDerivWithin_of_eventuallyEq hU_Icc hu hfg hgcd
        exact ⟨hcd, fun k hk => by
          rw [hiter k (by fin_cases hk <;> omega)]
          exact (hgbd k hk).trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  exact ⟨cH, CY, M_Y, hcH_pos, hMY_nn, hturn_eq, hHz_lb,
    fun μ hμ X hX u hu => bulkWeberY_matchF hK hhyp hreg hband hgeom hoverlap hμ hX hu,
    fun μ hμ X hX u hu => bulkWeberY_matchO hhyp hreg hband hgeom hoverlap hμ hX hu,
    hCY_bd, hY_joint_c,
    fun μ hμ X hX u hu => (hY_c3_and_bd μ hμ X hX u hu).1,
    fun μ hμ X hX k hk u hu => (hY_c3_and_bd μ hμ X hX u hu).2 k hk⟩

end BulkAssembly

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_bulk_weber_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_bulk_weber_coord

end FormalResearch.JacobiEigenvectors.Charts
