module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberChainWeights
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkGlobal

/-!
# Paper J, charts (P1): `ForbiddenAction` from the bulk geometry

On a bulk block (`HypOn`, `PrincipalReg F K 4`, energy band, overlap strictly inside the well) the `eq:tha-matchF` integrand
`arccosh(eps (X - B_0(v)) / (2 sqrt E_0(v)))` has argument `>= 1` on `(0, u_-]` (forbidden sign, `bulk_forb_sign`, `bulk_uMinus_props`)
and is continuous on `[u, u_-]` for `u > 0`: this is the hypothesis `ForbiddenAction` of `ewell_mono_chain` (`W_mono`,
`lem:cha-weber-env` (2)).  The argument is that of `bulkAF_pos` (`Charts/WeberCoordBulkGlobal.lean`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA

lemma ForbiddenAction.mono {Par : Type*} {F : SymbolFamily Par} {P K : Set Par} {Jlo Jhi : ℝ} (hPK : P ⊆ K)
    (h : ForbiddenAction F K Jlo Jhi) : ForbiddenAction F P Jlo Jhi :=
  fun μ hμ X hX => h μ (hPK hμ) X hX

/-- **`ForbiddenAction` on a bulk block**: the forbidden-collar integrand of `eq:tha-matchF` is `>= 0` and integrable on `[u, u_-]`, `u > 0`. -/
theorem forbiddenAction_of_geom {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) :
    ForbiddenAction F K Jlo Jhi := by
  intro μ hμ X hX
  have hreg2 : PrincipalReg F K 2 := ⟨⟨fun μ hμ => (hreg.1.1 μ hμ).of_le (by decide), fun i hi => hreg.1.2 i (by omega)⟩,
    ⟨fun μ hμ => (hreg.2.1 μ hμ).of_le (by decide), fun i hi => hreg.2.2 i (by omega)⟩⟩
  have ⟨g, hhypK⟩ := hhyp
  have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
  -- the argument of `arccosh` is `>= 1` on `(0, u_-]`
  have hge1 : ∀ v ∈ Ioc (0 : ℝ) (F.uMinus μ X),
      1 ≤ bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) := by
    intro v hv
    have hum_pos : 0 < F.uMinus μ X := lt_of_lt_of_le hv.1 hv.2
    have hfs := bulk_forb_sign hhyp hreg hband hgeom hoverlap hμ hX hum_pos
    have hεsq : bulkEps F μ X ^ 2 = 1 := by rcases bulkEps_eq_pos_or_neg hfs.1 with h | h <;> norm_num [h]
    have hL : 0 < F.L - v := by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]
    have hEpos : 0 < E0 F.L (F.G 0 μ) v := by
      unfold E0
      exact mul_pos (mul_pos hv.1 hL)
        (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb v ⟨hv.1.le, by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩))
    have h2E : 0 < 2 * Real.sqrt (E0 F.L (F.G 0 μ) v) := by positivity
    have hsq : (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) ^ 2 = 4 * E0 F.L (F.G 0 μ) v := by
      rw [mul_pow, Real.sq_sqrt hEpos.le]; ring
    have hTle : Tfun F.L (F.G 0 μ) (F.B 0 μ) X v ≤ 0 := by
      rcases hv.2.eq_or_lt with rfl | hlt
      · exact hp.2.2.1.le
      · exact (hp.2.2.2.1 v ⟨hv.1.le, hlt⟩).le
    have hnum_pos : 0 < bulkEps F μ X * (X - F.B 0 μ v) := hfs.2.1 v ⟨hv.1.le, hv.2⟩
    have hsq_num : (bulkEps F μ X * (X - F.B 0 μ v)) ^ 2 = (X - F.B 0 μ v) ^ 2 := by
      rw [mul_pow, hεsq, one_mul]
    rw [one_le_div h2E]
    unfold Tfun at hTle
    nlinarith only [hTle, hsq, hsq_num, hnum_pos, h2E]
  refine ⟨fun u hu => ?_, fun v hv => arccoshR_nonneg (hge1 v hv)⟩
  have hum_pos : 0 < F.uMinus μ X := lt_of_lt_of_le hu.1 hu.2
  have hcont : ContinuousOn (fun v => arccoshR (bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))))
      (Icc u (F.uMinus μ X)) := by
    have hG : ContinuousOn (F.G 0 μ) (Icc u (F.uMinus μ X)) :=
      (hreg.1.1 μ hμ).continuousOn.mono fun v hv => ⟨by linarith [hv.1, hu.1], by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩
    have hB : ContinuousOn (F.B 0 μ) (Icc u (F.uMinus μ X)) :=
      (hreg.2.1 μ hμ).continuousOn.mono fun v hv => ⟨by linarith [hv.1, hu.1], by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩
    have hE : ContinuousOn (E0 F.L (F.G 0 μ)) (Icc u (F.uMinus μ X)) := by
      unfold E0; exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul hG
    have hrat : ContinuousOn (fun v => bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))
        (Icc u (F.uMinus μ X)) := by
      refine (continuousOn_const.mul (continuousOn_const.sub hB)).div (continuousOn_const.mul hE.sqrt) ?_
      intro v hv
      have hv_pos : 0 < v := lt_of_lt_of_le hu.1 hv.1
      have hEpos : 0 < E0 F.L (F.G 0 μ) v := by
        unfold E0
        exact mul_pos (mul_pos hv_pos (by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]))
          (lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb v ⟨hv_pos.le, by linarith [hv.2, hp.2.1, hgeom.2.1, hgeom.2.2.2]⟩))
      positivity
    unfold arccoshR
    refine ContinuousOn.log (hrat.add ((hrat.pow 2).sub continuousOn_const).sqrt) ?_
    intro v hv
    have h1 := hge1 v ⟨lt_of_lt_of_le hu.1 hv.1, hv.2⟩
    have := Real.sqrt_nonneg ((bulkEps F μ X * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) ^ 2 - 1)
    positivity
  exact hcont.intervalIntegrable_of_Icc hu.2

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.forbiddenAction_of_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forbiddenAction_of_geom

end FormalResearch.JacobiEigenvectors.Charts
