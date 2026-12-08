module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkReg
public import FormalResearch.JacobiEigenvectors.TheoremA.Geometry
public import FormalResearch.JacobiEigenvectors.TheoremA.GeometryCollision
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkGlobalGeom

/-!
# Paper J, WP3b (global construction): global bulk Weber coordinate `Y(u; X)`

Defines the global bulk Weber coordinate `bulkWeberY` on `K × [Jlo, Jhi] × [0, c + σ]` (allowing
hard-edge collisions `X = B_0(0)` inside `[Jlo, Jhi]`) directly from the unique solutions of the
action identities `matchF` (`eq:tha-matchF`) on `[0, u_-]` and `matchO` (`eq:tha-matchO`) on
`[u_-, c + σ]`.

Sections 1–3 (symbol helpers, geometry, turning-point data) are in `WeberCoordBulkGlobalGeom.lean`,
which this file imports. This file proves:
- continuity of `u_-` and `ρ = q(u_-) / 2` on `K × [Jlo, Jhi]`,
- joint continuity of `iteratedDerivWithin i` of `bulkQRaw` and its `C^4` Hestenes extension
  `bulkQExt` up to order `4`,
- uniform positivity `1 - ρ q'(u_-) ≥ c_turn > 0` through both separated turns and collisions,
- `matchF`, `matchO`, `Y_bound`, and joint continuity of `(μ, X, u) ↦ bulkWeberY μ X u` on
  `K × [Jlo, Jhi] × [0, c + σ]`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA

section BulkGlobal

variable {Par : Type*} [TopologicalSpace Par]

/-! ### 4. Action integrals `bulkAF` and `thetaL` -/

/-- The forbidden-collar action integral `A_F(u; μ, X)` on `[0, u_-]`. -/
def bulkAF (F : SymbolFamily Par) (μ : Par) (X u : ℝ) : ℝ :=
  ∫ v in u..(F.uMinus μ X),
    arccoshR (bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))

omit [TopologicalSpace Par] in
lemma bulkAF_at_turn (F : SymbolFamily Par) (μ : Par) (X : ℝ) :
    bulkAF F μ X (F.uMinus μ X) = 0 := by
  unfold bulkAF; exact intervalIntegral.integral_same

/-- For `u ∈ [0, u_-)` on a bulk block, `bulkAF F μ X u > 0` strictly. -/
lemma bulkAF_pos {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) {u : ℝ} (hu0 : 0 ≤ u) (hu : u < F.uMinus μ X) :
    0 < bulkAF F μ X u := by
  have hreg2 : PrincipalReg F K 2 := ⟨⟨fun μ hμ => (hreg.1.1 μ hμ).of_le (by decide), fun i hi => hreg.1.2 i (by omega)⟩,
    ⟨fun μ hμ => (hreg.2.1 μ hμ).of_le (by decide), fun i hi => hreg.2.2 i (by omega)⟩⟩
  have ⟨g, hhypK⟩ := hhyp
  have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
  have hum_pos : 0 < F.uMinus μ X := lt_of_le_of_lt hu0 hu
  have hfs := bulk_forb_sign hhyp hreg hband hgeom hoverlap hμ hX hum_pos
  have hεsq : bulkEps F μ X ^ 2 = 1 := by rcases bulkEps_eq_pos_or_neg hfs.1 with h | h <;> norm_num [h]
  -- On `[m, u_-]` with `m = (u + u_-) / 2 > 0`, the integrand is continuous and strictly positive on `[m, u_-)`
  set m := (u + F.uMinus μ X) / 2
  have hm_gt : u < m := by simp only [m]; linarith
  have hm_lt : m < F.uMinus μ X := by simp only [m]; linarith
  have hm_pos : 0 < m := lt_of_le_of_lt hu0 hm_gt
  have hgt1 : ∀ v ∈ Ioo u (F.uMinus μ X),
      1 < bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) := by
    intro v hv
    have hv_pos : 0 < v := lt_of_le_of_lt hu0 hv.1
    have hEpos : 0 < E0 F.L (F.G 0 μ) v := by
      unfold E0
      exact mul_pos (mul_pos hv_pos (by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]))
        (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb v ⟨hv_pos.le, by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩))
    have h2E : 0 < 2 * Real.sqrt (E0 F.L (F.G 0 μ) v) := by positivity
    have hsq : (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) ^ 2 = 4 * E0 F.L (F.G 0 μ) v := by
      rw [mul_pow, Real.sq_sqrt hEpos.le]; ring
    have hTneg : Tfun F.L (F.G 0 μ) (F.B 0 μ) X v < 0 := hp.2.2.2.1 v ⟨hv_pos.le, hv.2⟩
    have hnum_pos : 0 < bulkEps F μ X * (X - F.B 0 μ v) := hfs.2.1 v ⟨hv_pos.le, hv.2.le⟩
    rw [one_lt_div h2E]
    have hsq_num : (bulkEps F μ X * (X - F.B 0 μ v)) ^ 2 = (X - F.B 0 μ v) ^ 2 := by
      rw [mul_pow, hεsq, one_mul]
    unfold Tfun at hTneg
    nlinarith only [hTneg, hsq, hsq_num, hnum_pos, h2E]
  have hge1 : ∀ v ∈ Icc m (F.uMinus μ X),
      1 ≤ bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) := by
    intro v hv
    rcases hv.2.eq_or_lt with rfl | hlt
    · have hEpos : 0 < E0 F.L (F.G 0 μ) (F.uMinus μ X) := by
        unfold E0
        exact mul_pos (mul_pos hum_pos (by linarith [hp.2.1, hgeom.2.1, hgeom.2.2.2]))
          (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb _ ⟨hum_pos.le, by linarith [hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩))
      have h2E : 0 < 2 * Real.sqrt (E0 F.L (F.G 0 μ) (F.uMinus μ X)) := by positivity
      have hsq : (2 * Real.sqrt (E0 F.L (F.G 0 μ) (F.uMinus μ X))) ^ 2 = 4 * E0 F.L (F.G 0 μ) (F.uMinus μ X) := by
        rw [mul_pow, Real.sq_sqrt hEpos.le]; ring
      have hT0 : Tfun F.L (F.G 0 μ) (F.B 0 μ) X (F.uMinus μ X) = 0 := hp.2.2.1
      have hnum_pos : 0 < bulkEps F μ X * (X - F.B 0 μ (F.uMinus μ X)) := hfs.2.1 _ ⟨hum_pos.le, le_rfl⟩
      rw [one_le_div h2E]
      have hsq_num : (bulkEps F μ X * (X - F.B 0 μ (F.uMinus μ X))) ^ 2 = (X - F.B 0 μ (F.uMinus μ X)) ^ 2 := by
        rw [mul_pow, hεsq, one_mul]
      unfold Tfun at hT0
      nlinarith only [hT0, hsq, hsq_num, hnum_pos, h2E]
    · exact (hgt1 v ⟨lt_of_lt_of_le hm_gt hv.1, hlt⟩).le
  have hcont_m : ContinuousOn (fun v => arccoshR (bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))))
      (Icc m (F.uMinus μ X)) := by
    have hG : ContinuousOn (F.G 0 μ) (Icc m (F.uMinus μ X)) :=
      (hreg.1.1 μ hμ).continuousOn.mono fun v hv => ⟨by linarith [hv.1], by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩
    have hB : ContinuousOn (F.B 0 μ) (Icc m (F.uMinus μ X)) :=
      (hreg.2.1 μ hμ).continuousOn.mono fun v hv => ⟨by linarith [hv.1], by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩
    have hE : ContinuousOn (E0 F.L (F.G 0 μ)) (Icc m (F.uMinus μ X)) := by
      unfold E0; exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul hG
    have hrat : ContinuousOn (fun v => bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))
        (Icc m (F.uMinus μ X)) := by
      refine (continuousOn_const.mul (continuousOn_const.sub hB)).div (continuousOn_const.mul hE.sqrt) ?_
      intro v hv
      have hv_pos : 0 < v := lt_of_lt_of_le hm_pos hv.1
      have hEpos : 0 < E0 F.L (F.G 0 μ) v := by
        unfold E0
        exact mul_pos (mul_pos hv_pos (by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]))
          (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb v ⟨hv_pos.le, by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩))
      positivity
    unfold arccoshR
    refine ContinuousOn.log (hrat.add ((hrat.pow 2).sub continuousOn_const).sqrt) ?_
    intro v hv; have h1 := hge1 v hv; positivity
  have hpos_m : 0 < ∫ v in m..(F.uMinus μ X),
      arccoshR (bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) := by
    refine intervalIntegral.integral_pos hm_lt hcont_m (fun v hv => arccoshR_nonneg (hge1 v ⟨hv.1.le, hv.2⟩))
      ⟨m, left_mem_Icc.mpr hm_lt.le, ?_⟩
    have h1 := hgt1 m ⟨hm_gt, hm_lt⟩
    unfold arccoshR
    exact Real.log_pos (by have : 0 ≤ Real.sqrt ((bulkEps F μ X * (X - F.B 0 μ m) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) m))) ^ 2 - 1) := Real.sqrt_nonneg _; linarith)
  have hnonneg_um : 0 ≤ ∫ v in u..m,
      arccoshR (bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hm_gt.le ?_
    show ∀ᵐ v ∂volume.restrict (Icc u m),
      0 ≤ arccoshR (bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    have hnull : volume (Icc u m \ Ioo u m) = 0 := by
      have hsub : Icc u m \ Ioo u m ⊆ ({u} : Set ℝ) ∪ {m} := fun v ⟨hv1, hv2⟩ => by
        simp only [mem_Icc, mem_Ioo, not_and_or, not_lt] at hv1 hv2
        rcases hv2 with h | h
        · exact Or.inl (le_antisymm h hv1.1)
        · exact Or.inr (le_antisymm hv1.2 h)
      exact measure_mono_null hsub (measure_union_null (measure_singleton u) (measure_singleton m))
    filter_upwards [compl_mem_ae_iff.mpr hnull] with v hv hv_icc
    have hv_ioo : v ∈ Ioo u m := by by_contra hnot; exact hv ⟨hv_icc, hnot⟩
    exact arccoshR_nonneg (hgt1 v ⟨hv_ioo.1, hv_ioo.2.trans hm_lt⟩).le
  -- `∫_u^{u_-} = ∫_u^m + ∫_m^{u_-}`: we need `IntervalIntegrable` on `[u, m]`
  have hint_um : IntervalIntegrable (fun v =>
      arccoshR (bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) volume u m := by
    -- Dominated by `log(2 M) - (1/2) log v` on `(u, m)`
    have hcomp_B : IsCompact (Icc (0 : ℝ) F.L) := isCompact_Icc
    obtain ⟨MB, hMB⟩ := hcomp_B.exists_bound_of_continuousOn (hreg.2.1 μ hμ).continuousOn
    set M := (|X| + max MB 0 + 1) / Real.sqrt ((F.L - (c + σ)) * g) + 1
    have hM_pos : 0 < M := by
      have hgpos : 0 < g := (hhypK μ hμ).gstar_pos
      have hden : 0 < Real.sqrt ((F.L - (c + σ)) * g) := Real.sqrt_pos.mpr (mul_pos (by linarith [hgeom.2.2.2]) hgpos)
      positivity
    have hcont_ioo : ContinuousOn (fun v =>
        arccoshR (bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) (Ioo u m) := by
      have hG : ContinuousOn (F.G 0 μ) (Ioo u m) :=
        (hreg.1.1 μ hμ).continuousOn.mono fun v hv => ⟨by linarith [hv.1], by linarith [hv.2, hm_lt, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩
      have hB : ContinuousOn (F.B 0 μ) (Ioo u m) :=
        (hreg.2.1 μ hμ).continuousOn.mono fun v hv => ⟨by linarith [hv.1], by linarith [hv.2, hm_lt, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩
      have hE : ContinuousOn (E0 F.L (F.G 0 μ)) (Ioo u m) := by
        unfold E0; exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul hG
      have hrat : ContinuousOn (fun v => bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) (Ioo u m) := by
        refine (continuousOn_const.mul (continuousOn_const.sub hB)).div (continuousOn_const.mul hE.sqrt) ?_
        intro v hv
        have hv_pos : 0 < v := lt_of_le_of_lt hu0 hv.1
        have hEpos : 0 < E0 F.L (F.G 0 μ) v := by
          unfold E0
          exact mul_pos (mul_pos hv_pos (by linarith [hv.2, hm_lt, hp.2.1, hgeom.2.1, hgeom.2.2.2]))
            (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb v ⟨hv_pos.le, by linarith [hv.2, hm_lt, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩))
        positivity
      unfold arccoshR
      refine ContinuousOn.log (hrat.add ((hrat.pow 2).sub continuousOn_const).sqrt) ?_
      intro v hv; have h1 := hgt1 v ⟨hv.1, hv.2.trans hm_lt⟩; positivity
    refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
    have hmeas : AEStronglyMeasurable (fun v =>
        arccoshR (bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))))
        (volume.restrict (uIcc u m)) := by
      rw [uIcc_of_le hm_gt.le, Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc.symm]
      exact hcont_ioo.aestronglyMeasurable measurableSet_Ioo
    have hdom_int : IntegrableOn (fun v : ℝ => Real.log (2 * M) - (1 / 2) * Real.log v) (uIcc u m) volume := by
      rw [uIcc_of_le hm_gt.le]
      have h1 : IntervalIntegrable (fun v : ℝ => Real.log (2 * M) - (1 / 2) * Real.log v) volume u m :=
        intervalIntegrable_const.sub ((intervalIntegral.intervalIntegrable_log').const_mul (1 / 2))
      exact h1.1.congr_set_ae MeasureTheory.Ioc_ae_eq_Icc.symm
    refine MeasureTheory.Integrable.mono' hdom_int hmeas ?_
    rw [uIcc_of_le hm_gt.le, ae_restrict_iff' measurableSet_Icc]
    have hnull : volume (Icc u m \ Ioo u m) = 0 := by
      have hsub : Icc u m \ Ioo u m ⊆ ({u} : Set ℝ) ∪ {m} := fun v ⟨hv1, hv2⟩ => by
        simp only [mem_Icc, mem_Ioo, not_and_or, not_lt] at hv1 hv2
        rcases hv2 with h | h
        · exact Or.inl (le_antisymm h hv1.1)
        · exact Or.inr (le_antisymm hv1.2 h)
      exact measure_mono_null hsub (measure_union_null (measure_singleton u) (measure_singleton m))
    filter_upwards [compl_mem_ae_iff.mpr hnull] with v hv hv_icc
    have hv_ioo : v ∈ Ioo u m := by by_contra hnot; exact hv ⟨hv_icc, hnot⟩
    have h1 := hgt1 v ⟨hv_ioo.1, hv_ioo.2.trans hm_lt⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (arccoshR_nonneg h1.le)]
    have hv_pos : 0 < v := lt_of_le_of_lt hu0 hv_ioo.1
    have hv_L : v ∈ Icc 0 F.L := ⟨hv_pos.le, by linarith [hv_ioo.2, hm_lt, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩
    have hε_abs : |bulkEps F μ X| = 1 := by rcases bulkEps_eq_pos_or_neg hfs.1 with h | h <;> simp [h]
    have hnum_le : bulkEps F μ X * (X - F.B 0 μ v) ≤ |X| + max MB 0 + 1 := by
      have hb := hMB v hv_L; rw [Real.norm_eq_abs] at hb
      calc bulkEps F μ X * (X - F.B 0 μ v) ≤ |bulkEps F μ X * (X - F.B 0 μ v)| := le_abs_self _
        _ = |X - F.B 0 μ v| := by rw [abs_mul, hε_abs, one_mul]
        _ ≤ |X| + |F.B 0 μ v| := abs_sub _ _
        _ ≤ |X| + max MB 0 + 1 := by linarith [le_max_left MB 0]
    have hden_ge : Real.sqrt ((F.L - (c + σ)) * g) * Real.sqrt v ≤ Real.sqrt (E0 F.L (F.G 0 μ) v) := by
      rw [← Real.sqrt_mul (mul_pos (by linarith [hgeom.2.2.2]) (hhypK μ hμ).gstar_pos).le]
      apply Real.sqrt_le_sqrt
      unfold E0
      have hG : g ≤ F.G 0 μ v := (hhypK μ hμ).G0_lb v hv_L
      have hLu : F.L - (c + σ) ≤ F.L - v := by linarith [hv_ioo.2, hm_lt, hp.2.1, hgeom.2.1, hgeom.2.2.1]
      have hprod : (F.L - (c + σ)) * g ≤ (F.L - v) * F.G 0 μ v :=
        mul_le_mul hLu hG (hhypK μ hμ).gstar_pos.le (by linarith [hv_L.2])
      nlinarith only [hprod, hv_pos]
    set x := bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))
    have hx_le : x ≤ M / Real.sqrt v := by
      have hgpos : 0 < g := (hhypK μ hμ).gstar_pos
      have hd1 : 0 < Real.sqrt ((F.L - (c + σ)) * g) := Real.sqrt_pos.mpr (mul_pos (by linarith [hgeom.2.2.2]) hgpos)
      have hd2 : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
      calc x = (bulkEps F μ X * (X - F.B 0 μ v)) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) := rfl
        _ ≤ (|X| + max MB 0 + 1) / (2 * (Real.sqrt ((F.L - (c + σ)) * g) * Real.sqrt v)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) (by linarith)
        _ ≤ ((|X| + max MB 0 + 1) / Real.sqrt ((F.L - (c + σ)) * g)) / Real.sqrt v := by
            rw [div_div]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        _ ≤ M / Real.sqrt v := div_le_div_of_nonneg_right (by simp only [M]; linarith) hd2.le
    unfold arccoshR
    have hsq_le : Real.sqrt (x ^ 2 - 1) ≤ x := by rw [Real.sqrt_le_left (by linarith)]; linarith
    have hlog_le : Real.log (x + Real.sqrt (x ^ 2 - 1)) ≤ Real.log (2 * M / Real.sqrt v) :=
      Real.log_le_log (by positivity) (by
        have : 2 * x ≤ 2 * (M / Real.sqrt v) := by linarith
        have : 2 * (M / Real.sqrt v) = 2 * M / Real.sqrt v := by ring
        linarith)
    rw [Real.log_div (by positivity) (Real.sqrt_pos.mpr hv_pos).ne', Real.log_sqrt hv_pos.le] at hlog_le
    linarith
  unfold bulkAF
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_um (hcont_m.intervalIntegrable_of_Icc hm_lt.le)]
  linarith

/-- `thetaL` lies in `[0, π u]` for all `u ≥ 0`, and strictly in `(0, π u)` for `u ∈ (u_-, c + σ]`. -/
lemma thetaL_bounds {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) {u : ℝ} (hu : u ∈ Icc 0 (c + σ)) :
    0 ≤ thetaL F.L (F.G 0 μ) (F.B 0 μ) X u ∧
    thetaL F.L (F.G 0 μ) (F.B 0 μ) X u ≤ Real.pi * u ∧
    (F.uMinus μ X < u → 0 < thetaL F.L (F.G 0 μ) (F.B 0 μ) X u ∧
      thetaL F.L (F.G 0 μ) (F.B 0 μ) X u < Real.pi * u) := by
  have hreg2 : PrincipalReg F K 2 := ⟨⟨fun μ hμ => (hreg.1.1 μ hμ).of_le (by decide), fun i hi => hreg.1.2 i (by omega)⟩,
    ⟨fun μ hμ => (hreg.2.1 μ hμ).of_le (by decide), fun i hi => hreg.2.2 i (by omega)⟩⟩
  have ⟨g, hhypK⟩ := hhyp
  have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ c + σ →
      IntervalIntegrable (fun v => Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) volume a b := by
    intro a b ha hab hb
    refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
    have hcont_ioo : ContinuousOn (fun v => Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) (Ioo a b) := by
      have hG : ContinuousOn (F.G 0 μ) (Ioo a b) :=
        (hreg.1.1 μ hμ).continuousOn.mono fun v hv => ⟨by linarith [hv.1], by linarith [hv.2, hgeom.2.2.2]⟩
      have hB : ContinuousOn (F.B 0 μ) (Ioo a b) :=
        (hreg.2.1 μ hμ).continuousOn.mono fun v hv => ⟨by linarith [hv.1], by linarith [hv.2, hgeom.2.2.2]⟩
      have hE : ContinuousOn (E0 F.L (F.G 0 μ)) (Ioo a b) := by
        unfold E0; exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul hG
      refine Real.continuous_arccos.comp_continuousOn ((continuousOn_const.sub hB).div (continuousOn_const.mul hE.sqrt) ?_)
      intro v hv
      have hv_pos : 0 < v := lt_of_le_of_lt ha hv.1
      have hEpos : 0 < E0 F.L (F.G 0 μ) v := by
        unfold E0
        exact mul_pos (mul_pos hv_pos (by linarith [hv.2, hgeom.2.2.2]))
          (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb v ⟨hv_pos.le, by linarith [hv.2, hgeom.2.2.2]⟩))
      positivity
    have hmeas : AEStronglyMeasurable (fun v => Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))))
        (volume.restrict (uIcc a b)) := by
      rw [uIcc_of_le hab, Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc.symm]
      exact hcont_ioo.aestronglyMeasurable measurableSet_Ioo
    refine MeasureTheory.Integrable.mono' (MeasureTheory.integrableOn_const (C := Real.pi)
      (hs := by rw [uIcc_of_le hab]; exact measure_Icc_lt_top.ne)) hmeas ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.arccos_nonneg _)]
    exact Real.arccos_le_pi _
  refine ⟨?_, ?_, ?_⟩
  · unfold thetaL
    exact intervalIntegral.integral_nonneg hu.1 fun v _ => Real.arccos_nonneg _
  · unfold thetaL
    have hle := intervalIntegral.integral_mono_on hu.1 (hint 0 u le_rfl hu.1 hu.2) intervalIntegrable_const
      fun v _ => Real.arccos_le_pi _
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hle
  · intro hum_lt
    -- On `[m, u]` where `m = (u_- + u) / 2 ∈ (u_-, u)`, `T > 0`, so `0 < arccos < π`!
    set m := (F.uMinus μ X + u) / 2
    have hm_gt : F.uMinus μ X < m := by simp only [m]; linarith
    have hm_lt : m < u := by simp only [m]; linarith
    have hm_pos : 0 < m := lt_of_le_of_lt hp.1 hm_gt
    have hcont_mu : ContinuousOn (fun v => Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) (Icc m u) := by
      have hG : ContinuousOn (F.G 0 μ) (Icc m u) :=
        (hreg.1.1 μ hμ).continuousOn.mono fun v hv => ⟨by linarith [hv.1], by linarith [hv.2, hu.2, hgeom.2.2.2]⟩
      have hB : ContinuousOn (F.B 0 μ) (Icc m u) :=
        (hreg.2.1 μ hμ).continuousOn.mono fun v hv => ⟨by linarith [hv.1], by linarith [hv.2, hu.2, hgeom.2.2.2]⟩
      have hE : ContinuousOn (E0 F.L (F.G 0 μ)) (Icc m u) := by
        unfold E0; exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul hG
      refine Real.continuous_arccos.comp_continuousOn ((continuousOn_const.sub hB).div (continuousOn_const.mul hE.sqrt) ?_)
      intro v hv
      have hv_pos : 0 < v := lt_of_lt_of_le hm_pos hv.1
      have hEpos : 0 < E0 F.L (F.G 0 μ) v := by
        unfold E0
        exact mul_pos (mul_pos hv_pos (by linarith [hv.2, hu.2, hgeom.2.2.2]))
          (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb v ⟨hv_pos.le, by linarith [hv.2, hu.2, hgeom.2.2.2]⟩))
      positivity
    have hstrict : ∀ v ∈ Icc m u, 0 < Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) ∧
        Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) < Real.pi := by
      intro v hv
      have hv_pos : 0 < v := lt_of_lt_of_le hm_pos hv.1
      have hTpos : 0 < Tfun F.L (F.G 0 μ) (F.B 0 μ) X v := hp.2.2.2.2.1 v ⟨lt_of_lt_of_le hm_gt hv.1, hv.2.trans hu.2⟩
      have hEpos : 0 < E0 F.L (F.G 0 μ) v := by
        unfold E0
        exact mul_pos (mul_pos hv_pos (by linarith [hv.2, hu.2, hgeom.2.2.2]))
          (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb v ⟨hv_pos.le, by linarith [hv.2, hu.2, hgeom.2.2.2]⟩))
      have h2E : 0 < 2 * Real.sqrt (E0 F.L (F.G 0 μ) v) := by positivity
      have hsq : (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) ^ 2 = 4 * E0 F.L (F.G 0 μ) v := by
        rw [mul_pow, Real.sq_sqrt hEpos.le]; ring
      have habs : |(X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))| < 1 := by
        rw [abs_div, abs_of_pos h2E, div_lt_one h2E, abs_lt]
        unfold Tfun at hTpos
        constructor <;> nlinarith only [hTpos, hsq, h2E]
      have h1 := (abs_lt.mp habs).1
      have h2 := (abs_lt.mp habs).2
      constructor
      · rw [← Real.arccos_one]; exact Real.arccos_lt_arccos h1.le h2 le_rfl
      · rw [← Real.arccos_neg_one]; exact Real.arccos_lt_arccos le_rfl h1 h2.le
    have hsplit : thetaL F.L (F.G 0 μ) (F.B 0 μ) X u =
        (∫ v in (0 : ℝ)..m, Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) +
        (∫ v in m..u, Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint 0 m le_rfl hm_pos.le (hm_lt.le.trans hu.2))
        (hint m u hm_pos.le hm_lt.le hu.2)).symm
    have h0m_nonneg : 0 ≤ ∫ v in (0 : ℝ)..m, Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) :=
      intervalIntegral.integral_nonneg hm_pos.le fun v _ => Real.arccos_nonneg _
    have h0m_le : (∫ v in (0 : ℝ)..m, Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) ≤ Real.pi * m := by
      have h := intervalIntegral.integral_mono_on hm_pos.le (hint 0 m le_rfl hm_pos.le (hm_lt.le.trans hu.2))
        intervalIntegrable_const fun v _ => Real.arccos_le_pi _
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using h
    have hmu_pos : 0 < ∫ v in m..u, Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) :=
      intervalIntegral.integral_pos hm_lt hcont_mu (fun v hv => (hstrict v ⟨hv.1.le, hv.2⟩).1.le)
        ⟨u, right_mem_Icc.mpr hm_lt.le, (hstrict u (right_mem_Icc.mpr hm_lt.le)).1⟩
    have hmu_lt : (∫ v in m..u, Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) < Real.pi * (u - m) := by
      have hpos_diff : 0 < ∫ v in m..u, (Real.pi - Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) :=
        intervalIntegral.integral_pos hm_lt (continuousOn_const.sub hcont_mu)
          (fun v hv => by linarith [(hstrict v ⟨hv.1.le, hv.2⟩).2])
          ⟨u, right_mem_Icc.mpr hm_lt.le, by linarith [(hstrict u (right_mem_Icc.mpr hm_lt.le)).2]⟩
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont_mu.intervalIntegrable_of_Icc hm_lt.le)] at hpos_diff
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hpos_diff
      linarith
    exact ⟨by linarith, by linarith⟩

/-- At the turning point `u = F.uMinus μ X`, `Omod u_- (2 ρ) = thetaL(u_-)`. -/
lemma thetaL_at_turn {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) :
    Omod (F.uMinus μ X) (2 * bulkRho F μ X) = thetaL F.L (F.G 0 μ) (F.B 0 μ) X (F.uMinus μ X) := by
  have hreg2 : PrincipalReg F K 2 := ⟨⟨fun μ hμ => (hreg.1.1 μ hμ).of_le (by decide), fun i hi => hreg.1.2 i (by omega)⟩,
    ⟨fun μ hμ => (hreg.2.1 μ hμ).of_le (by decide), fun i hi => hreg.2.2 i (by omega)⟩⟩
  have ⟨g, hhypK⟩ := hhyp
  have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
  have hrho := (bulk_rho_and_turn_slope hK hhyp hreg hband hgeom hoverlap).1 μ hμ X hX
  rcases hp.1.eq_or_lt with h0 | hpos
  · have hrho0 : bulkRho F μ X = 0 := sq_eq_zero_iff.mp (by linarith [hrho.1, h0])
    rw [← h0, hrho0, mul_zero, Omod_zero]
    unfold thetaL; simp
  · have hfs := bulk_forb_sign hhyp hreg hband hgeom hoverlap hμ hX hpos
    have hsq_u : Real.sqrt (F.uMinus μ X) = |bulkRho F μ X| := by
      rw [hrho.1, Real.sqrt_sq_eq_abs]
    rcases bulkEps_eq_pos_or_neg hfs.1 with hε | hε
    · -- `ε = 1`: `ρ > 0`, `2 ρ = 2 √u_-`, `arccos = 0` on `(0, u_-)`
      have hρ_pos : 0 < bulkRho F μ X := by rw [hε, one_mul] at hfs; exact hfs.2.2
      have h2ρ : 2 * bulkRho F μ X = 2 * Real.sqrt (F.uMinus μ X) := by
        rw [hsq_u, abs_of_pos hρ_pos]
      rw [h2ρ, Omod_top]
      unfold thetaL
      have hcongr : ∫ v in (0 : ℝ)..(F.uMinus μ X),
          Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) =
          ∫ _v in (0 : ℝ)..(F.uMinus μ X), (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hsub : ∀ v ∈ Ioo 0 (F.uMinus μ X),
            Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) = 0 := by
          intro v hv
          have hpos_v : 0 < X - F.B 0 μ v := by
            have := hfs.2.1 v ⟨hv.1.le, hv.2.le⟩; rwa [hε, one_mul] at this
          have hTneg : Tfun F.L (F.G 0 μ) (F.B 0 μ) X v < 0 := hp.2.2.2.1 v ⟨hv.1.le, hv.2⟩
          have hEpos : 0 < E0 F.L (F.G 0 μ) v := by
            unfold E0
            exact mul_pos (mul_pos hv.1 (by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]))
              (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb v ⟨hv.1.le, by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩))
          have h2E : 0 < 2 * Real.sqrt (E0 F.L (F.G 0 μ) v) := by positivity
          have hsq : (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) ^ 2 = 4 * E0 F.L (F.G 0 μ) v := by
            rw [mul_pow, Real.sq_sqrt hEpos.le]; ring
          have hge1 : 1 ≤ (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) := by
            rw [one_le_div h2E]; unfold Tfun at hTneg; nlinarith only [hTneg, hsq, hpos_v, h2E]
          exact Real.arccos_eq_zero.mpr hge1
        have hnull : volume (Ioc 0 (F.uMinus μ X) \ Ioo 0 (F.uMinus μ X)) = 0 := by
          have : Ioc 0 (F.uMinus μ X) \ Ioo 0 (F.uMinus μ X) ⊆ {F.uMinus μ X} := by
            intro v ⟨hv1, hv2⟩; simp only [mem_Ioc, mem_Ioo, not_and_or, not_lt] at hv1 hv2
            rcases hv2 with h | h
            · linarith [hv1.1]
            · exact le_antisymm hv1.2 h
          exact measure_mono_null this (measure_singleton _)
        filter_upwards [compl_mem_ae_iff.mpr hnull] with v hv hv_ioc
        rw [uIoc_of_le hpos.le] at hv_ioc
        exact hsub v (by by_contra hnot; exact hv ⟨hv_ioc, hnot⟩)
      rw [hcongr]; simp
    · -- `ε = -1`: `ρ < 0`, `2 ρ = -2 √u_-`, `arccos = π` on `(0, u_-)`
      have hρ_neg : bulkRho F μ X < 0 := by rw [hε] at hfs; linarith [hfs.2.2]
      have h2ρ : 2 * bulkRho F μ X = -(2 * Real.sqrt (F.uMinus μ X)) := by
        rw [hsq_u, abs_of_neg hρ_neg]; ring
      rw [h2ρ, Omod_bot hpos.le]
      unfold thetaL
      have hconst : ∫ _v in (0 : ℝ)..(F.uMinus μ X), Real.pi = Real.pi * F.uMinus μ X := by
        simp [mul_comm]
      rw [← hconst]
      symm
      refine intervalIntegral.integral_congr_ae ?_
      have hsub : ∀ v ∈ Ioo 0 (F.uMinus μ X),
          Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) = Real.pi := by
        intro v hv
        have hneg_v : X - F.B 0 μ v < 0 := by
          have := hfs.2.1 v ⟨hv.1.le, hv.2.le⟩; rw [hε] at this; linarith
        have hTneg : Tfun F.L (F.G 0 μ) (F.B 0 μ) X v < 0 := hp.2.2.2.1 v ⟨hv.1.le, hv.2⟩
        have hEpos : 0 < E0 F.L (F.G 0 μ) v := by
          unfold E0
          exact mul_pos (mul_pos hv.1 (by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]))
            (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb v ⟨hv.1.le, by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩))
        have h2E : 0 < 2 * Real.sqrt (E0 F.L (F.G 0 μ) v) := by positivity
        have hsq : (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) ^ 2 = 4 * E0 F.L (F.G 0 μ) v := by
          rw [mul_pow, Real.sq_sqrt hEpos.le]; ring
        have hle1 : (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) ≤ -1 := by
          rw [div_le_iff₀ h2E]; unfold Tfun at hTneg; nlinarith only [hTneg, hsq, hneg_v, h2E]
        exact Real.arccos_eq_pi.mpr hle1
      have hnull : volume (Ioc 0 (F.uMinus μ X) \ Ioo 0 (F.uMinus μ X)) = 0 := by
        have : Ioc 0 (F.uMinus μ X) \ Ioo 0 (F.uMinus μ X) ⊆ {F.uMinus μ X} := by
          intro v ⟨hv1, hv2⟩; simp only [mem_Ioc, mem_Ioo, not_and_or, not_lt] at hv1 hv2
          rcases hv2 with h | h
          · linarith [hv1.1]
          · exact le_antisymm hv1.2 h
        exact measure_mono_null this (measure_singleton _)
      filter_upwards [compl_mem_ae_iff.mpr hnull] with v hv hv_ioc
      rw [uIoc_of_le hpos.le] at hv_ioc
      have hv_ioo : v ∈ Ioo 0 (F.uMinus μ X) := by
        by_contra hnot; exact hv ⟨hv_ioc, hnot⟩
      exact hsub v hv_ioo

/-- Joint continuity of `thetaL` on `(K ×ˢ Icc Jlo Jhi) ×ˢ Icc 0 (c + σ)`, including through
hard-edge collisions `X = B_0(0)` and `u = 0`. -/
lemma thetaL_continuousOn {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L) :
    ContinuousOn (fun q : (Par × ℝ) × ℝ => thetaL F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2 q.2)
      ((K ×ˢ Icc Jlo Jhi) ×ˢ Icc 0 (c + σ)) := by
  set P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi
  set D : Set ((Par × ℝ) × ℝ) := P ×ˢ Icc 0 (c + σ)
  have ⟨g, hhypK⟩ := hhyp
  have hG_c : ContinuousOn (fun r : Par × ℝ => F.G 0 r.1 r.2) (K ×ˢ Icc 0 F.L) := by
    simpa [iteratedDerivWithin_zero] using hreg.1.2 0 (Nat.zero_le 4)
  have hB_c : ContinuousOn (fun r : Par × ℝ => F.B 0 r.1 r.2) (K ×ˢ Icc 0 F.L) := by
    simpa [iteratedDerivWithin_zero] using hreg.2.2 0 (Nat.zero_le 4)
  -- Helper: integrability of `arccos(...)` on `[a, b] ⊆ [0, c + σ]`
  have hint : ∀ (p : Par × ℝ), p ∈ P → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ c + σ →
      IntervalIntegrable (fun v => Real.arccos ((p.2 - F.B 0 p.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) v)))) volume a b := by
    intro p hp a b ha hab hb
    refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
    have hcont_ioo : ContinuousOn (fun v => Real.arccos ((p.2 - F.B 0 p.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) v)))) (Ioo a b) := by
      have hG : ContinuousOn (F.G 0 p.1) (Ioo a b) :=
        (hreg.1.1 p.1 hp.1).continuousOn.mono fun v hv => ⟨by linarith [hv.1], by linarith [hv.2, hgeom.2.2.2]⟩
      have hB : ContinuousOn (F.B 0 p.1) (Ioo a b) :=
        (hreg.2.1 p.1 hp.1).continuousOn.mono fun v hv => ⟨by linarith [hv.1], by linarith [hv.2, hgeom.2.2.2]⟩
      have hE : ContinuousOn (E0 F.L (F.G 0 p.1)) (Ioo a b) := by
        unfold E0; exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul hG
      refine Real.continuous_arccos.comp_continuousOn ((continuousOn_const.sub hB).div (continuousOn_const.mul hE.sqrt) ?_)
      intro v hv
      have hv_pos : 0 < v := lt_of_le_of_lt ha hv.1
      have hEpos : 0 < E0 F.L (F.G 0 p.1) v := by
        unfold E0
        exact mul_pos (mul_pos hv_pos (by linarith [hv.2, hgeom.2.2.2]))
          (lt_of_lt_of_le (hhypK p.1 hp.1).gstar_pos ((hhypK p.1 hp.1).G0_lb v ⟨hv_pos.le, by linarith [hv.2, hgeom.2.2.2]⟩))
      positivity
    have hmeas : AEStronglyMeasurable (fun v => Real.arccos ((p.2 - F.B 0 p.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) v))))
        (volume.restrict (uIcc a b)) := by
      rw [uIcc_of_le hab, Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc.symm]
      exact hcont_ioo.aestronglyMeasurable measurableSet_Ioo
    refine MeasureTheory.Integrable.mono' (MeasureTheory.integrableOn_const (C := Real.pi)
      (hs := by rw [uIcc_of_le hab]; exact measure_Icc_lt_top.ne)) hmeas ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.arccos_nonneg _)]
    exact Real.arccos_le_pi _
  -- Check `ContinuousWithinAt` at each `q0 = (p0, u0) ∈ D` using `ε / 3` truncation at `δ > 0`
  intro q0 hq0
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set δ := min (ε / (6 * Real.pi)) (c + σ)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1])
  have hδ_le : δ ≤ c + σ := min_le_right _ _
  have hπδ : Real.pi * δ ≤ ε / 6 := by
    have h1 : δ ≤ ε / (6 * Real.pi) := min_le_left _ _
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  -- Bound on `|∫_a^b arccos| ≤ π * |b - a|`
  have hint_lip : ∀ (p : Par × ℝ), p ∈ P → ∀ a b : ℝ, a ∈ Icc 0 (c + σ) → b ∈ Icc 0 (c + σ) →
      |∫ v in a..b, Real.arccos ((p.2 - F.B 0 p.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) v)))| ≤ Real.pi * |b - a| := by
    intro p hp a b ha hb
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr hab),
        abs_of_nonneg (intervalIntegral.integral_nonneg hab fun v _ => Real.arccos_nonneg _)]
      have h := intervalIntegral.integral_mono_on hab (hint p hp a b ha.1 hab hb.2)
        intervalIntegrable_const fun v _ => Real.arccos_le_pi _
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
    · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos (sub_nonpos.mpr hba),
        abs_of_nonneg (intervalIntegral.integral_nonneg hba fun v _ => Real.arccos_nonneg _)]
      have h := intervalIntegral.integral_mono_on hba (hint p hp b a hb.1 hba ha.2)
        intervalIntegrable_const fun v _ => Real.arccos_le_pi _
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith only [h]
  rcases le_or_gt q0.2 δ with hu0_le | hu0_gt
  · -- Near `u0 ≤ δ`: for `|u - u0| < δ`, `u ≤ 2 δ`, so both `thetaL` are `≤ 2 π δ ≤ ε / 3 < ε`!
    filter_upwards [nhdsWithin_le_nhds (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const))
        continuous_const |>.mem_nhds (by simpa using hδ_pos : |q0.2 - q0.2| < δ)), self_mem_nhdsWithin] with q hq_dist hqD
    have hq2_le : q.2 ≤ 2 * δ := by
      have hq_sub : |q.2 - q0.2| < δ := hq_dist
      linarith only [(abs_lt.mp hq_sub).2, hu0_le]
    have h1 := hint_lip q.1 hqD.1 0 q.2 ⟨le_rfl, by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]⟩ hqD.2
    have h2 := hint_lip q0.1 hq0.1 0 q0.2 ⟨le_rfl, by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]⟩ hq0.2
    rw [Real.dist_eq]
    unfold thetaL
    rw [sub_zero, abs_of_nonneg hqD.2.1] at h1
    rw [sub_zero, abs_of_nonneg hq0.2.1] at h2
    have htri := abs_sub (∫ v in (0 : ℝ)..q.2, Real.arccos ((q.1.2 - F.B 0 q.1.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) v))))
      (∫ v in (0 : ℝ)..q0.2, Real.arccos ((q0.1.2 - F.B 0 q0.1.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 q0.1.1) v))))
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith only [htri, h1, h2, hq2_le, hu0_le, hπδ, hε, hpi]
  · -- `u0 > δ`: split `∫_0^u = ∫_0^δ + ∫_δ^u`; the `∫_δ^u` part is continuous by `continuous_integral_Icc_of_continuous`!
    set I_δ : (Par × ℝ) × ℝ → ℝ := fun q =>
      ∫ v in δ..q.2, Real.arccos ((q.1.2 - F.B 0 q.1.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) v)))
    have hIδ_cont : ContinuousOn I_δ (P ×ˢ Icc δ (c + σ)) := by
      -- Substitute `v = δ + t * (u - δ)` for `t ∈ [0, 1]`
      rw [continuousOn_iff_continuous_domRestrict]
      have hrew : (fun r : P ×ˢ Icc δ (c + σ) => I_δ r.1) =
          fun r : P ×ˢ Icc δ (c + σ) => (r.1.2 - δ) * ∫ t in (0 : ℝ)..1,
            Real.arccos ((r.1.1.2 - F.B 0 r.1.1.1 (δ + t * (r.1.2 - δ))) /
              (2 * Real.sqrt (E0 F.L (F.G 0 r.1.1.1) (δ + t * (r.1.2 - δ))))) := by
        ext ⟨⟨p, u⟩, hp, hu⟩
        dsimp only [I_δ]
        rcases eq_or_ne (u - δ) 0 with hd | hd
        · have heq : u = δ := by linarith
          rw [heq, intervalIntegral.integral_same, sub_self, zero_mul]
        · have h1 := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
            (fun y => Real.arccos ((p.2 - F.B 0 p.1 (δ + y)) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) (δ + y))))) hd
          simp only [zero_mul, one_mul, smul_eq_mul] at h1
          have h2 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := u - δ)
            (fun v => Real.arccos ((p.2 - F.B 0 p.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) v)))) δ
          simp only [add_zero, show δ + (u - δ) = u by ring] at h2
          rw [← h2, h1]; field_simp
      change Continuous (fun r : P ×ˢ Icc δ (c + σ) => I_δ r.1)
      rw [hrew]
      refine ((continuous_snd.comp continuous_subtype_val).sub continuous_const).mul ?_
      refine continuous_integral_Icc_of_continuous zero_le_one ?_
      have harg_c : Continuous (fun z : (P ×ˢ Icc δ (c + σ)) × Icc (0 : ℝ) 1 =>
          δ + (z.2 : ℝ) * (z.1.1.2 - δ)) :=
        continuous_const.add ((continuous_subtype_val.comp continuous_snd).mul
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).sub continuous_const))
      have harg_mem : ∀ z : (P ×ˢ Icc δ (c + σ)) × Icc (0 : ℝ) 1,
          δ + (z.2 : ℝ) * (z.1.1.2 - δ) ∈ Icc δ (c + σ) := fun z =>
        ⟨by nlinarith only [z.2.2.1, z.1.2.2.1], by nlinarith only [z.2.2.2, z.1.2.2.1, z.1.2.2.2]⟩
      have hG_z : Continuous (fun z : (P ×ˢ Icc δ (c + σ)) × Icc (0 : ℝ) 1 =>
          F.G 0 z.1.1.1.1 (δ + (z.2 : ℝ) * (z.1.1.2 - δ))) :=
        hG_c.comp_continuous (((continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk harg_c))
          fun z => ⟨z.1.2.1.1, by linarith [(harg_mem z).1], by linarith [(harg_mem z).2, hgeom.2.2.2]⟩
      have hB_z : Continuous (fun z : (P ×ˢ Icc δ (c + σ)) × Icc (0 : ℝ) 1 =>
          F.B 0 z.1.1.1.1 (δ + (z.2 : ℝ) * (z.1.1.2 - δ))) :=
        hB_c.comp_continuous (((continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk harg_c))
          fun z => ⟨z.1.2.1.1, by linarith [(harg_mem z).1], by linarith [(harg_mem z).2, hgeom.2.2.2]⟩
      have hE_z : Continuous (fun z : (P ×ˢ Icc δ (c + σ)) × Icc (0 : ℝ) 1 =>
          E0 F.L (F.G 0 z.1.1.1.1) (δ + (z.2 : ℝ) * (z.1.1.2 - δ))) := by
        unfold E0; exact (harg_c.mul (continuous_const.sub harg_c)).mul hG_z
      have hX_z : Continuous (fun z : (P ×ˢ Icc δ (c + σ)) × Icc (0 : ℝ) 1 => z.1.1.1.2) :=
        continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
      refine Real.continuous_arccos.comp ((hX_z.sub hB_z).div (continuous_const.mul hE_z.sqrt) ?_)
      intro z
      have hm := harg_mem z
      have hEpos : 0 < E0 F.L (F.G 0 z.1.1.1.1) (δ + (z.2 : ℝ) * (z.1.1.2 - δ)) := by
        unfold E0
        exact mul_pos (mul_pos (lt_of_lt_of_le hδ_pos hm.1) (by linarith [hm.2, hgeom.2.2.2]))
          (lt_of_lt_of_le (hhypK z.1.1.1.1 z.1.2.1.1).gstar_pos ((hhypK z.1.1.1.1 z.1.2.1.1).G0_lb _ ⟨by linarith [hm.1], by linarith [hm.2, hgeom.2.2.2]⟩))
      positivity
    have hIδ_at := (Metric.tendsto_nhds.mp (hIδ_cont q0 ⟨hq0.1, hu0_gt.le, hq0.2.2⟩)) (ε / 2) (half_pos hε)
    have hmem_gt : {q : (Par × ℝ) × ℝ | δ < q.2} ∈ 𝓝 q0 :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds hu0_gt
    rw [eventually_nhdsWithin_iff] at hIδ_at
    filter_upwards [nhdsWithin_le_nhds hIδ_at, nhdsWithin_le_nhds hmem_gt, self_mem_nhdsWithin] with q hqU hq_gt hqD
    have hI_diff : |I_δ q - I_δ q0| < ε / 2 := by
      have := hqU ⟨hqD.1, hq_gt.le, hqD.2.2⟩
      rwa [Real.dist_eq] at this
    have hsp_q : thetaL F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2 q.2 =
        (∫ v in (0 : ℝ)..δ, Real.arccos ((q.1.2 - F.B 0 q.1.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) v)))) + I_δ q :=
      (intervalIntegral.integral_add_adjacent_intervals (hint q.1 hqD.1 0 δ le_rfl hδ_pos.le hδ_le)
        (hint q.1 hqD.1 δ q.2 hδ_pos.le hq_gt.le hqD.2.2)).symm
    have hsp_q0 : thetaL F.L (F.G 0 q0.1.1) (F.B 0 q0.1.1) q0.1.2 q0.2 =
        (∫ v in (0 : ℝ)..δ, Real.arccos ((q0.1.2 - F.B 0 q0.1.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 q0.1.1) v)))) + I_δ q0 :=
      (intervalIntegral.integral_add_adjacent_intervals (hint q0.1 hq0.1 0 δ le_rfl hδ_pos.le hδ_le)
        (hint q0.1 hq0.1 δ q0.2 hδ_pos.le hu0_gt.le hq0.2.2)).symm
    have htail_q := hint_lip q.1 hqD.1 0 δ ⟨le_rfl, by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]⟩ ⟨hδ_pos.le, hδ_le⟩
    have htail_q0 := hint_lip q0.1 hq0.1 0 δ ⟨le_rfl, by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]⟩ ⟨hδ_pos.le, hδ_le⟩
    rw [sub_zero, abs_of_nonneg hδ_pos.le] at htail_q htail_q0
    rw [Real.dist_eq, hsp_q, hsp_q0]
    have htri : |((∫ v in (0 : ℝ)..δ, Real.arccos ((q.1.2 - F.B 0 q.1.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) v)))) + I_δ q) -
        ((∫ v in (0 : ℝ)..δ, Real.arccos ((q0.1.2 - F.B 0 q0.1.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 q0.1.1) v)))) + I_δ q0)| ≤
        |∫ v in (0 : ℝ)..δ, Real.arccos ((q.1.2 - F.B 0 q.1.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) v)))| +
        |∫ v in (0 : ℝ)..δ, Real.arccos ((q0.1.2 - F.B 0 q0.1.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 q0.1.1) v)))| +
        |I_δ q - I_δ q0| := by
      set a1 := ∫ v in (0 : ℝ)..δ, Real.arccos ((q.1.2 - F.B 0 q.1.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 q.1.1) v)))
      set a2 := ∫ v in (0 : ℝ)..δ, Real.arccos ((q0.1.2 - F.B 0 q0.1.1 v) / (2 * Real.sqrt (E0 F.L (F.G 0 q0.1.1) v)))
      have h1 : (a1 + I_δ q) - (a2 + I_δ q0) = (a1 - a2) + (I_δ q - I_δ q0) := by ring
      rw [h1]
      linarith only [abs_add_le (a1 - a2) (I_δ q - I_δ q0), abs_sub a1 a2]
    linarith only [htri, htail_q, htail_q0, hI_diff, hπδ, hε]

/-! ### 5. Global definition of `bulkWeberY`, `matchF`, `matchO`, `Y_bound` -/

/-- Global definition of the bulk Weber coordinate `Y(u; μ, X)` on `[0, c + σ]`:
- on `[0, u_-]`: `bulkEps * z` where `z ≥ 2 √u` uniquely solves `Fmod u z = bulkAF F μ X u`
  (and `0` at a hard-edge collision `u = u_- = 0`);
- on `(u_-, c + σ]`: the unique `z ∈ [-2 √u, 2 √u]` solving `Omod u z = thetaL(u)`. -/
def bulkWeberY (F : SymbolFamily Par) (μ : Par) (X u : ℝ) : ℝ :=
  if _hu : u < F.uMinus μ X then
    if hA : 0 ≤ u ∧ 0 < bulkAF F μ X u then
      bulkEps F μ X * (existsUnique_Fmod_eq hA.1 hA.2).choose
    else 0
  else
    if hth : 0 ≤ u ∧ 0 ≤ thetaL F.L (F.G 0 μ) (F.B 0 μ) X u ∧
        thetaL F.L (F.G 0 μ) (F.B 0 μ) X u ≤ Real.pi * u then
      (existsUnique_Omod_eq hth.1 hth.2.1 hth.2.2).choose
    else 0

lemma bulkWeberY_at_turn {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) :
    bulkWeberY F μ X (F.uMinus μ X) = 2 * bulkRho F μ X := by
  have hreg2 : PrincipalReg F K 2 := ⟨⟨fun μ hμ => (hreg.1.1 μ hμ).of_le (by decide), fun i hi => hreg.1.2 i (by omega)⟩,
    ⟨fun μ hμ => (hreg.2.1 μ hμ).of_le (by decide), fun i hi => hreg.2.2 i (by omega)⟩⟩
  have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
  have hrho := (bulk_rho_and_turn_slope hK hhyp hreg hband hgeom hoverlap).1 μ hμ X hX
  have htb := thetaL_bounds hhyp hreg hband hgeom hoverlap hμ hX ⟨hp.1, by linarith [hp.2.1, hgeom.2.1, hgeom.2.2.1]⟩
  have hth : 0 ≤ F.uMinus μ X ∧ 0 ≤ thetaL F.L (F.G 0 μ) (F.B 0 μ) X (F.uMinus μ X) ∧
      thetaL F.L (F.G 0 μ) (F.B 0 μ) X (F.uMinus μ X) ≤ Real.pi * F.uMinus μ X := ⟨hp.1, htb.1, htb.2.1⟩
  unfold bulkWeberY
  simp only [lt_irrefl, ↓reduceDIte, hth]
  have huniq := (existsUnique_Omod_eq hth.1 hth.2.1 hth.2.2).choose_spec.2
  have hsq : Real.sqrt (F.uMinus μ X) = |bulkRho F μ X| := by rw [hrho.1, Real.sqrt_sq_eq_abs]
  have hmem : 2 * bulkRho F μ X ∈ Icc (-(2 * Real.sqrt (F.uMinus μ X))) (2 * Real.sqrt (F.uMinus μ X)) := by
    rw [hsq]; exact ⟨by linarith [neg_abs_le (bulkRho F μ X)], by linarith [le_abs_self (bulkRho F μ X)]⟩
  exact (huniq (2 * bulkRho F μ X) ⟨hmem, thetaL_at_turn hK hhyp hreg hband hgeom hoverlap hμ hX⟩).symm

lemma bulkWeberY_matchF {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) {u : ℝ} (hu : u ∈ Icc 0 (F.uMinus μ X)) :
    (∫ v in u..(bulkWeberY F μ X u ^ 2 / 4), arccoshR (|bulkWeberY F μ X u| / (2 * Real.sqrt v))) =
      ∫ v in u..(F.uMinus μ X),
        arccoshR (SignType.sign (X - F.B 0 μ 0) * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) := by
  rcases hu.2.eq_or_lt with rfl | hlt
  · rw [bulkWeberY_at_turn hK hhyp hreg hband hgeom hoverlap hμ hX]
    have hrho := (bulk_rho_and_turn_slope hK hhyp hreg hband hgeom hoverlap).1 μ hμ X hX
    have htop : (2 * bulkRho F μ X) ^ 2 / 4 = F.uMinus μ X := by rw [hrho.1]; ring
    rw [htop, intervalIntegral.integral_same, intervalIntegral.integral_same]
  · have hApos : 0 < bulkAF F μ X u := bulkAF_pos hhyp hreg hband hgeom hoverlap hμ hX hu.1 hlt
    have hA : 0 ≤ u ∧ 0 < bulkAF F μ X u := ⟨hu.1, hApos⟩
    have hY_eq : bulkWeberY F μ X u = bulkEps F μ X * (existsUnique_Fmod_eq hA.1 hA.2).choose := by
      unfold bulkWeberY
      simp only [hlt, hA.1, hA.2, and_self, ↓reduceDIte]
    rw [hY_eq]
    have hum_pos : 0 < F.uMinus μ X := lt_of_le_of_lt hu.1 hlt
    have hfs := bulk_forb_sign hhyp hreg hband hgeom hoverlap hμ hX hum_pos
    have hε_abs : |bulkEps F μ X| = 1 := by rcases bulkEps_eq_pos_or_neg hfs.1 with h | h <;> simp [h]
    have hε_sq : bulkEps F μ X ^ 2 = 1 := by rcases bulkEps_eq_pos_or_neg hfs.1 with h | h <;> norm_num [h]
    set z := (existsUnique_Fmod_eq hA.1 hA.2).choose
    have hz := (existsUnique_Fmod_eq hA.1 hA.2).choose_spec.1
    have hz_pos : 0 < z := lt_of_le_of_lt (by positivity) hz.1
    have habs : |bulkEps F μ X * z| = z := by rw [abs_mul, hε_abs, one_mul, abs_of_pos hz_pos]
    have hsq : (bulkEps F μ X * z) ^ 2 = z ^ 2 := by rw [mul_pow, hε_sq, one_mul]
    have h4u : 4 * u ≤ z ^ 2 := by
      have hsq2 : (2 * Real.sqrt u) ^ 2 = 4 * u := by rw [mul_pow, Real.sq_sqrt hu.1]; ring
      nlinarith only [hz.1, hsq2, Real.sqrt_nonneg u]
    rw [habs, hsq, integral_arccoshR_eq_Fmod hu.1 hz_pos h4u, hz.2]
    rfl

lemma bulkWeberY_matchO {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) {u : ℝ} (hu : u ∈ Icc (F.uMinus μ X) (c + σ)) :
    (∫ t in (bulkWeberY F μ X u)..(2 * Real.sqrt u), Real.sqrt (u - t ^ 2 / 4)) =
      thetaL F.L (F.G 0 μ) (F.B 0 μ) X u := by
  have hreg2 : PrincipalReg F K 2 := ⟨⟨fun μ hμ => (hreg.1.1 μ hμ).of_le (by decide), fun i hi => hreg.1.2 i (by omega)⟩,
    ⟨fun μ hμ => (hreg.2.1 μ hμ).of_le (by decide), fun i hi => hreg.2.2 i (by omega)⟩⟩
  have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
  have hu0 : 0 ≤ u := le_trans hp.1 hu.1
  have hnot : ¬ u < F.uMinus μ X := not_lt.mpr hu.1
  have htb := thetaL_bounds hhyp hreg hband hgeom hoverlap hμ hX ⟨hu0, hu.2⟩
  have hth : 0 ≤ u ∧ 0 ≤ thetaL F.L (F.G 0 μ) (F.B 0 μ) X u ∧
      thetaL F.L (F.G 0 μ) (F.B 0 μ) X u ≤ Real.pi * u := ⟨hu0, htb.1, htb.2.1⟩
  unfold bulkWeberY
  simp only [hnot, hth, ↓reduceDIte]
  exact (existsUnique_Omod_eq hth.1 hth.2.1 hth.2.2).choose_spec.1.2

/-- Uniform `C^0` bound `|bulkWeberY μ X u| ≤ CY` on `K × [Jlo, Jhi] × [0, c + σ]`. -/
lemma bulkWeberY_bound {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) :
    ∃ CY : ℝ, 0 < CY ∧ ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), |bulkWeberY F μ X u| ≤ CY := by
  have hreg2 : PrincipalReg F K 2 := ⟨⟨fun μ hμ => (hreg.1.1 μ hμ).of_le (by decide), fun i hi => hreg.1.2 i (by omega)⟩,
    ⟨fun μ hμ => (hreg.2.1 μ hμ).of_le (by decide), fun i hi => hreg.2.2 i (by omega)⟩⟩
  have ⟨g, hhypK⟩ := hhyp
  -- Uniform bound `M_q` on `|bulkQRaw|` on `P ×ˢ Icc 0 (c + σ)`
  have ⟨_, _, hExt_c⟩ := bulkQExt_reg (Jlo := Jlo) (Jhi := Jhi) hhyp hreg hgeom
  set c_top := c + σ
  have hctop_pos : 0 < c_top := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hQ0_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkQExt F q.1.1 q.1.2 q.2)
      ((K ×ˢ Icc Jlo Jhi) ×ˢ Icc (-(c_top / 16)) c_top) := by
    simpa [iteratedDerivWithin_zero] using hExt_c 0 (Nat.zero_le 4)
  have hcomp : IsCompact ((K ×ˢ Icc Jlo Jhi) ×ˢ Icc (-(c_top / 16)) c_top) :=
    (hK.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨Mq, hMq⟩ := hcomp.exists_bound_of_continuousOn hQ0_c
  set M := max Mq 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- On `[0, u_-]`, `arccoshR (|q(v)| / (2 √v)) ≤ log (M / √v)` (for `v > 0`) since `arccoshR x ≤ log(2 x)`!
  -- Actually `∫_0^{u_-} log(2 M / (2 √v)) dv ≤ ∫_0^{c_top} (log M - (1/2) log v) dv = c_top * (|log M| + |log c_top| + 1)`.
  set A_max : ℝ := c_top * (|Real.log (2 * M)| + |Real.log c_top| + 1) + 1
  have hA_pos : 0 < A_max := by positivity
  set CY : ℝ := 2 * Real.sqrt c_top + 2 * Real.sqrt A_max + 1
  refine ⟨CY, by positivity, fun μ hμ X hX u hu => ?_⟩
  have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
  by_cases hlt : u < F.uMinus μ X
  · -- Forbidden side: `z^2 - 4 u ≤ 4 * Fmod u z = 4 * bulkAF F μ X u ≤ 4 * A_max` (by `Fmod_ge_sq`!)
    have hle : u ≤ F.uMinus μ X := hlt.le
    have hApos : 0 < bulkAF F μ X u := bulkAF_pos hhyp hreg hband hgeom hoverlap hμ hX hu.1 hlt
    have hA : 0 ≤ u ∧ 0 < bulkAF F μ X u := ⟨hu.1, hApos⟩
    have hY_eq : bulkWeberY F μ X u = bulkEps F μ X * (existsUnique_Fmod_eq hA.1 hA.2).choose := by
      unfold bulkWeberY
      simp only [hlt, hA.1, hA.2, and_self, ↓reduceDIte]
    rw [hY_eq]
    have hum_pos : 0 < F.uMinus μ X := lt_of_le_of_lt hu.1 hlt
    have hfs := bulk_forb_sign hhyp hreg hband hgeom hoverlap hμ hX hum_pos
    have hε_abs : |bulkEps F μ X| = 1 := by rcases bulkEps_eq_pos_or_neg hfs.1 with h | h <;> simp [h]
    set z := (existsUnique_Fmod_eq hA.1 hA.2).choose
    have hz := (existsUnique_Fmod_eq hA.1 hA.2).choose_spec.1
    rw [abs_mul, hε_abs, one_mul, abs_of_nonneg (le_trans (by positivity) hz.1.le)]
    -- Bound `bulkAF F μ X u ≤ A_max`
    have hAF_le : bulkAF F μ X u ≤ A_max := by
        unfold bulkAF
        have hdom : ∀ v ∈ Ioo u (F.uMinus μ X),
            arccoshR (bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) ≤
              Real.log (2 * M) - (1 / 2) * Real.log v := by
          intro v hv
          have hv_pos : 0 < v := lt_of_le_of_lt hu.1 hv.1
          have hv_top : v ≤ c_top := by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.1]
          have hLG : 0 < (F.L - v) * F.G 0 μ v :=
            mul_pos (by linarith [hv_top, hgeom.2.2.2]) (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb v ⟨hv_pos.le, by linarith [hv_top, hgeom.2.2.2]⟩))
          have hrew : bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) =
              (bulkEps F μ X * bulkQRaw F μ X v) / (2 * Real.sqrt v) := by
            rw [mul_div_assoc, ← bulkQRaw_div_two_sqrt hv_pos hLG]; ring
          rw [hrew]
          set x := (bulkEps F μ X * bulkQRaw F μ X v) / (2 * Real.sqrt v)
          have hqv_le : |bulkQRaw F μ X v| ≤ M := by
            have hmem : ((μ, X), v) ∈ (K ×ˢ Icc Jlo Jhi) ×ˢ Icc (-(c_top / 16)) c_top :=
              ⟨⟨hμ, hX⟩, by linarith, hv_top⟩
            have hbd := hMq ((μ, X), v) hmem
            rw [Real.norm_eq_abs] at hbd
            have hqeq : bulkQExt F μ X v = bulkQRaw F μ X v := by unfold bulkQExt hestenes4; simp [hv_pos.le]
            rw [hqeq] at hbd
            exact hbd.trans (le_max_left _ _)
          have hx_pos : 0 < x := by
            have h1 := hfs.2.1 v ⟨hv_pos.le, hv.2.le⟩
            have hE : 0 < E0 F.L (F.G 0 μ) v := by unfold E0; rw [mul_assoc]; exact mul_pos hv_pos hLG
            have : x = bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) := hrew.symm
            rw [this]; positivity
          have hx_le : x ≤ M / (2 * Real.sqrt v) := by
            have hnum : bulkEps F μ X * bulkQRaw F μ X v ≤ M := by
              calc bulkEps F μ X * bulkQRaw F μ X v ≤ |bulkEps F μ X * bulkQRaw F μ X v| := le_abs_self _
                _ = |bulkQRaw F μ X v| := by rw [abs_mul, hε_abs, one_mul]
                _ ≤ M := hqv_le
            exact div_le_div_of_nonneg_right hnum (by positivity)
          -- `arccoshR x = log (x + √(x^2 - 1)) ≤ log (2 x) ≤ log (2 M / √v) = log (2 M) - (1/2) log v`
          unfold arccoshR
          have hsq_le : Real.sqrt (x ^ 2 - 1) ≤ x := by
            rw [Real.sqrt_le_left hx_pos.le]; linarith
          have hsum_le : x + Real.sqrt (x ^ 2 - 1) ≤ 2 * M / Real.sqrt v := by
            have : 2 * x ≤ M / Real.sqrt v := by
              have h2v : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
              have h1 := mul_le_mul_of_nonneg_left hx_le (by norm_num : (0 : ℝ) ≤ 2)
              have h2 : 2 * (M / (2 * Real.sqrt v)) = M / Real.sqrt v := by field_simp
              linarith
            have : M / Real.sqrt v ≤ 2 * M / Real.sqrt v := by
              exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
            linarith
          have hlog_le : Real.log (x + Real.sqrt (x ^ 2 - 1)) ≤ Real.log (2 * M / Real.sqrt v) :=
            Real.log_le_log (by positivity) hsum_le
          rw [Real.log_div (by positivity) (Real.sqrt_pos.mpr hv_pos).ne', Real.log_sqrt hv_pos.le] at hlog_le
          linarith
        -- Integrate `hdom` over `[u, u_-] ⊆ [0, c_top]`
        have hint_dom : IntervalIntegrable (fun v : ℝ => Real.log (2 * M) - (1 / 2) * Real.log v) volume u (F.uMinus μ X) :=
          intervalIntegrable_const.sub ((intervalIntegral.intervalIntegrable_log').const_mul (1 / 2))
        have hint_lhs : IntervalIntegrable (fun v =>
            arccoshR (bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) volume u (F.uMinus μ X) := by
          refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
          have hcont_ioo : ContinuousOn (fun v =>
              arccoshR (bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) (Ioo u (F.uMinus μ X)) := by
            have hG : ContinuousOn (F.G 0 μ) (Ioo u (F.uMinus μ X)) :=
              (hreg.1.1 μ hμ).continuousOn.mono fun v hv => ⟨by linarith [hv.1, hu.1], by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩
            have hB : ContinuousOn (F.B 0 μ) (Ioo u (F.uMinus μ X)) :=
              (hreg.2.1 μ hμ).continuousOn.mono fun v hv => ⟨by linarith [hv.1, hu.1], by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩
            have hE : ContinuousOn (E0 F.L (F.G 0 μ)) (Ioo u (F.uMinus μ X)) := by
              unfold E0; exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul hG
            have hrat : ContinuousOn (fun v => bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))
                (Ioo u (F.uMinus μ X)) := by
              refine (continuousOn_const.mul (continuousOn_const.sub hB)).div (continuousOn_const.mul hE.sqrt) ?_
              intro v hv
              have hv_pos : 0 < v := lt_of_le_of_lt hu.1 hv.1
              have hEpos : 0 < E0 F.L (F.G 0 μ) v := by
                unfold E0
                exact mul_pos (mul_pos hv_pos (by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]))
                  (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb v ⟨hv_pos.le, by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩))
              positivity
            unfold arccoshR
            refine ContinuousOn.log (hrat.add ((hrat.pow 2).sub continuousOn_const).sqrt) ?_
            intro v hv
            have hv_pos : 0 < v := lt_of_le_of_lt hu.1 hv.1
            have hEpos : 0 < E0 F.L (F.G 0 μ) v := by
              unfold E0
              exact mul_pos (mul_pos hv_pos (by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]))
                (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb v ⟨hv_pos.le, by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩))
            have h1 := hfs.2.1 v ⟨hv_pos.le, hv.2.le⟩
            have hpos_r : 0 < bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) := by positivity
            positivity
          have hmeas : AEStronglyMeasurable (fun v =>
              arccoshR (bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))))
              (volume.restrict (uIcc u (F.uMinus μ X))) := by
            rw [uIcc_of_le hle, Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc.symm]
            exact hcont_ioo.aestronglyMeasurable measurableSet_Ioo
          have hint_dom_on : IntegrableOn (fun v : ℝ => Real.log (2 * M) - (1 / 2) * Real.log v) (uIcc u (F.uMinus μ X)) volume := by
            rw [uIcc_of_le hle]
            exact hint_dom.1.congr_set_ae MeasureTheory.Ioc_ae_eq_Icc.symm
          refine MeasureTheory.Integrable.mono' hint_dom_on hmeas ?_
          rw [uIcc_of_le hle, ae_restrict_iff' measurableSet_Icc]
          have hnull : volume (Icc u (F.uMinus μ X) \ Ioo u (F.uMinus μ X)) = 0 := by
            have hsub : Icc u (F.uMinus μ X) \ Ioo u (F.uMinus μ X) ⊆ ({u} : Set ℝ) ∪ {F.uMinus μ X} := by
              intro v ⟨hv1, hv2⟩; simp only [mem_Icc, mem_Ioo, not_and_or, not_lt] at hv1 hv2
              rcases hv2 with h | h
              · exact Or.inl (le_antisymm h hv1.1)
              · exact Or.inr (le_antisymm hv1.2 h)
            exact measure_mono_null hsub (measure_union_null (measure_singleton u) (measure_singleton (F.uMinus μ X)))
          filter_upwards [compl_mem_ae_iff.mpr hnull] with v hv hv_icc
          have hv_ioo : v ∈ Ioo u (F.uMinus μ X) := by by_contra hnot; exact hv ⟨hv_icc, hnot⟩
          have hge1 : 1 ≤ bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) := by
            have hv_pos : 0 < v := lt_of_le_of_lt hu.1 hv_ioo.1
            have hEpos : 0 < E0 F.L (F.G 0 μ) v := by
              unfold E0
              exact mul_pos (mul_pos hv_pos (by linarith [hv_ioo.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]))
                (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb v ⟨hv_pos.le, by linarith [hv_ioo.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩))
            have h2E : 0 < 2 * Real.sqrt (E0 F.L (F.G 0 μ) v) := by positivity
            have hsq : (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) ^ 2 = 4 * E0 F.L (F.G 0 μ) v := by
              rw [mul_pow, Real.sq_sqrt hEpos.le]; ring
            have hεsq : bulkEps F μ X ^ 2 = 1 := by rcases bulkEps_eq_pos_or_neg hfs.1 with h | h <;> norm_num [h]
            have hsq_num : (bulkEps F μ X * (X - F.B 0 μ v)) ^ 2 = (X - F.B 0 μ v) ^ 2 := by rw [mul_pow, hεsq, one_mul]
            have hTneg : Tfun F.L (F.G 0 μ) (F.B 0 μ) X v < 0 := hp.2.2.2.1 v ⟨hv_pos.le, hv_ioo.2⟩
            have hnum_pos : 0 < bulkEps F μ X * (X - F.B 0 μ v) := hfs.2.1 v ⟨hv_pos.le, hv_ioo.2.le⟩
            rw [one_le_div h2E]; unfold Tfun at hTneg; nlinarith only [hTneg, hsq, hsq_num, hnum_pos, h2E]
          rw [Real.norm_eq_abs, abs_of_nonneg (arccoshR_nonneg hge1)]
          exact hdom v hv_ioo
        have hmono : (∫ v in u..(F.uMinus μ X),
            arccoshR (bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) ≤
            ∫ v in u..(F.uMinus μ X), (Real.log (2 * M) - (1 / 2) * Real.log v) := by
          refine intervalIntegral.integral_mono_ae_restrict hle hint_lhs hint_dom ?_
          show ∀ᵐ v ∂volume.restrict (Icc u (F.uMinus μ X)),
            arccoshR (bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) ≤
              Real.log (2 * M) - (1 / 2) * Real.log v
          rw [ae_restrict_iff' measurableSet_Icc]
          have hnull : volume (Icc u (F.uMinus μ X) \ Ioo u (F.uMinus μ X)) = 0 := by
            have hsub : Icc u (F.uMinus μ X) \ Ioo u (F.uMinus μ X) ⊆ ({u} : Set ℝ) ∪ {F.uMinus μ X} := by
              intro v ⟨hv1, hv2⟩; simp only [mem_Icc, mem_Ioo, not_and_or, not_lt] at hv1 hv2
              rcases hv2 with h | h
              · exact Or.inl (le_antisymm h hv1.1)
              · exact Or.inr (le_antisymm hv1.2 h)
            exact measure_mono_null hsub (measure_union_null (measure_singleton u) (measure_singleton (F.uMinus μ X)))
          filter_upwards [compl_mem_ae_iff.mpr hnull] with v hv hv_icc
          exact hdom v (by by_contra hnot; exact hv ⟨hv_icc, hnot⟩)
        -- Evaluate `∫_u^{u_-} (log (2M) - (1/2) log v) dv`
        have heval : ∫ v in u..(F.uMinus μ X), (Real.log (2 * M) - (1 / 2) * Real.log v) =
            (F.uMinus μ X - u) * Real.log (2 * M) -
            (1 / 2) * (F.uMinus μ X * Real.log (F.uMinus μ X) - u * Real.log u - (F.uMinus μ X - u)) := by
          rw [intervalIntegral.integral_sub intervalIntegrable_const ((intervalIntegral.intervalIntegrable_log').const_mul (1 / 2)),
            intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_log]
          ring
        refine hmono.trans ?_
        rw [heval]
        have hum_top : F.uMinus μ X ≤ c_top := by linarith [hp.2.1, hgeom.2.1, hgeom.2.2.1]
        have ha3 : (F.uMinus μ X - u) * Real.log (2 * M) ≤ c_top * |Real.log (2 * M)| := by
          calc (F.uMinus μ X - u) * Real.log (2 * M) ≤ (F.uMinus μ X - u) * |Real.log (2 * M)| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr hle)
            _ ≤ c_top * |Real.log (2 * M)| := mul_le_mul_of_nonneg_right (by linarith [hu.1, hum_top]) (abs_nonneg _)
        have hlog_half : ∀ x : ℝ, 0 < x → Real.log x ≤ x / 2 := fun x hx => by
          have h1 := Real.log_le_sub_one_of_pos (half_pos hx)
          rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h1
          have h2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
          linarith
        have h1_tight : ∀ t ∈ Icc (0 : ℝ) c_top, |t * Real.log t| ≤ c_top * (|Real.log c_top| + 1 / 2) := by
          intro t ht
          rcases ht.1.eq_or_lt with rfl | ht_pos
          · simp; positivity
          · by_cases ht1 : t ≤ 1
            · have hl := hlog_half (c_top / t) (div_pos hctop_pos ht_pos)
              rw [Real.log_div hctop_pos.ne' ht_pos.ne'] at hl
              have hmul : t * Real.log c_top - t * Real.log t ≤ c_top / 2 := by
                have := mul_le_mul_of_nonneg_left hl ht_pos.le
                have hrew : t * (c_top / t / 2) = c_top / 2 := by field_simp
                rw [hrew] at this; linarith
              have hneg : Real.log t ≤ 0 := Real.log_nonpos ht_pos.le ht1
              rw [abs_mul, abs_of_pos ht_pos, abs_of_nonpos hneg]
              have h3 : -(t * Real.log c_top) ≤ c_top * |Real.log c_top| := by
                calc -(t * Real.log c_top) = t * (-Real.log c_top) := by ring
                  _ ≤ t * |Real.log c_top| := mul_le_mul_of_nonneg_left (neg_le_abs _) ht_pos.le
                  _ ≤ c_top * |Real.log c_top| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
              linarith only [hmul, h3]
            · push Not at ht1
              have hpos_l : 0 ≤ Real.log t := Real.log_nonneg ht1.le
              have hle_l : Real.log t ≤ Real.log c_top := Real.log_le_log ht_pos ht.2
              rw [abs_mul, abs_of_pos ht_pos, abs_of_nonneg hpos_l]
              calc t * Real.log t ≤ c_top * Real.log c_top := mul_le_mul ht.2 hle_l hpos_l hctop_pos.le
                _ ≤ c_top * |Real.log c_top| := mul_le_mul_of_nonneg_left (le_abs_self _) hctop_pos.le
                _ ≤ c_top * (|Real.log c_top| + 1 / 2) := by nlinarith only [hctop_pos]
        have ht1 := (abs_le.mp (h1_tight (F.uMinus μ X) ⟨hp.1, hum_top⟩)).1
        have ht2 := (abs_le.mp (h1_tight u ⟨hu.1, hu.2⟩)).2
        simp only [A_max]
        linarith only [ha3, ht1, ht2, hu.1, hum_top]
    -- From `Fmod_ge_sq`: `(1/4) * (z - 2 √u)^2 ≤ Fmod u z = bulkAF ≤ A_max`
    have hFge := Fmod_ge_sq hu.1 hz.1.le
    have hdiff_sq : (z - 2 * Real.sqrt u) ^ 2 ≤ (2 * Real.sqrt A_max) ^ 2 := by
      have hsqA : (2 * Real.sqrt A_max) ^ 2 = 4 * A_max := by rw [mul_pow, Real.sq_sqrt hA_pos.le]; ring
      linarith [hFge, hz.2, hAF_le, hsqA]
    have hdiff_le : z - 2 * Real.sqrt u ≤ 2 * Real.sqrt A_max := by
      nlinarith only [hdiff_sq, hz.1, Real.sqrt_nonneg A_max]
    have hsq_u : 2 * Real.sqrt u ≤ 2 * Real.sqrt c_top := by gcongr; exact hu.2
    simp only [CY]; linarith only [hdiff_le, hsq_u]
  · -- Oscillatory side: `|Y| ≤ 2 √u ≤ 2 √c_top ≤ CY`
    unfold bulkWeberY
    have htb := thetaL_bounds hhyp hreg hband hgeom hoverlap hμ hX hu
    have hth : 0 ≤ u ∧ 0 ≤ thetaL F.L (F.G 0 μ) (F.B 0 μ) X u ∧
        thetaL F.L (F.G 0 μ) (F.B 0 μ) X u ≤ Real.pi * u := ⟨hu.1, htb.1, htb.2.1⟩
    simp only [hlt, hth.1, hth.2.1, hth.2.2, and_self, ↓reduceDIte]
    have hmem := (existsUnique_Omod_eq hth.1 hth.2.1 hth.2.2).choose_spec.1.1
    have habs : |(existsUnique_Omod_eq hth.1 hth.2.1 hth.2.2).choose| ≤ 2 * Real.sqrt u := abs_le.mpr hmem
    have hsq : 2 * Real.sqrt u ≤ 2 * Real.sqrt c_top := by gcongr; exact hu.2
    have hA_nn : 0 ≤ 2 * Real.sqrt A_max := by positivity
    simp only [CY]; linarith only [habs, hsq, hA_nn]

end BulkGlobal

end FormalResearch.JacobiEigenvectors.Charts

