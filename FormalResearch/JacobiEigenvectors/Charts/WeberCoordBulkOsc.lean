module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkTurn

/-!
# Paper J, WP3b (part 1): oscillatory away-from-turn bulk Weber–Langer coordinate

Split from `WeberCoordBulk.lean`. Contains the turning-point factor `bulkWeberHz`, the local `C^3`
transfer and uniform `iteratedFDeriv` lemmas (section 1), and the oscillatory away-from-turn
regularity `bulk_osc_away_reg` on `u ≥ u_- + x0 / 2` (section 2). Imported by
`WeberCoordBulkForb.lean`, and through it by `WeberCoordBulk.lean`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

section BulkOsc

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
lemma bulk_osc_away_reg {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ x0 : ℝ}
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

end BulkOsc

end FormalResearch.JacobiEigenvectors.Charts
