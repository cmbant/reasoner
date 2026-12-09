module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulk

/-!
# Paper J, charts (Phase III, `P2b`): the uniform slope of `T(·; X)` at the turning point

Source: `thmA.tex` `lem:tha-geom` (a)--(b) (simple turn, transverse collision), used for the `V₀` bounds of
`charts.tex` `eq:cha-V0weber`.

`T = 4E₀ - Q₀² = P₀²(4u - q²)` (`Tfun`) vanishes simply at `u_-`, also at the hard-edge collision `u_- = 0`
(`T'(0) = 4 L G₀(0)`).  `bulk_T_slope_lb`: `|T(u; X)| ≥ d |u - u_-|` on `[0, c + σ]` with one `d > 0` for the whole
block `K × [Jlo, Jhi]`.  Proof: the Hadamard quotient `T/(u - u_-) = ∫₀¹ T'(u_- + t(u - u_-)) dt` is jointly continuous
(`bulkTder_continuousOn`, `bulk_uMinus_continuousOn`) and positive (`bulkTder_uMinus_pos`, the sign of `T`), on a
compact set.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

section Slope

variable {Par : Type*} [TopologicalSpace Par]

/-- `T'(v) = 4 ((L - 2v) G₀ + v (L - v) G₀') + 2 (X - B₀) B₀'` (the derivative of `Tfun`). -/
def bulkTder (F : SymbolFamily Par) (μ : Par) (X v : ℝ) : ℝ :=
  4 * ((F.L - 2 * v) * F.G 0 μ v + v * (F.L - v) * derivWithin (F.G 0 μ) (Icc 0 F.L) v) +
    2 * (X - F.B 0 μ v) * derivWithin (F.B 0 μ) (Icc 0 F.L) v

lemma hasDerivWithinAt_Tfun {F : SymbolFamily Par} {K : Set Par} (hreg : PrincipalReg F K 4)
    {μ : Par} (hμ : μ ∈ K) (X : ℝ) {v : ℝ} (hv : v ∈ Icc 0 F.L) :
    HasDerivWithinAt (Tfun F.L (F.G 0 μ) (F.B 0 μ) X) (bulkTder F μ X v) (Icc 0 F.L) v := by
  have hG : HasDerivWithinAt (F.G 0 μ) (derivWithin (F.G 0 μ) (Icc 0 F.L) v) (Icc 0 F.L) v :=
    (((hreg.1.1 μ hμ).differentiableOn (by norm_num)) v hv).hasDerivWithinAt
  have hB : HasDerivWithinAt (F.B 0 μ) (derivWithin (F.B 0 μ) (Icc 0 F.L) v) (Icc 0 F.L) v :=
    (((hreg.2.1 μ hμ).differentiableOn (by norm_num)) v hv).hasDerivWithinAt
  have h1 : HasDerivWithinAt (fun v : ℝ => v) 1 (Icc 0 F.L) v := hasDerivWithinAt_id v _
  have h2 : HasDerivWithinAt (fun v : ℝ => F.L - v) (-1) (Icc 0 F.L) v := by
    have := (hasDerivWithinAt_const v (Icc 0 F.L) F.L).fun_sub h1
    simpa using this
  have h3 := ((h1.fun_mul h2).fun_mul hG)
  have h4 := ((hasDerivWithinAt_const v (Icc 0 F.L) X).fun_sub hB).fun_pow 2
  have h5 := (h3.const_mul 4).fun_sub h4
  have e : (Tfun F.L (F.G 0 μ) (F.B 0 μ) X) = fun v => 4 * (v * (F.L - v) * F.G 0 μ v) - (X - F.B 0 μ v) ^ 2 := by
    funext v; simp [Tfun, E0]
  rw [e]
  refine h5.congr_deriv ?_
  unfold bulkTder
  push_cast
  ring


lemma bulkTder_continuousOn {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi : ℝ} (hreg : PrincipalReg F K 4) :
    ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkTder F q.1.1 q.1.2 q.2)
      ((K ×ˢ Icc Jlo Jhi) ×ˢ Icc 0 F.L) := by
  set S : Set ((Par × ℝ) × ℝ) := (K ×ˢ Icc Jlo Jhi) ×ˢ Icc 0 F.L with hS
  have hmap : MapsTo (fun q : (Par × ℝ) × ℝ => (q.1.1, q.2)) S (K ×ˢ Icc 0 F.L) :=
    fun q hq => ⟨hq.1.1, hq.2⟩
  have hproj : ContinuousOn (fun q : (Par × ℝ) × ℝ => (q.1.1, q.2)) S :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd |>.continuousOn
  have cG : ContinuousOn (fun q : (Par × ℝ) × ℝ => F.G 0 q.1.1 q.2) S := by
    have := (hreg.1.2 0 (by norm_num)).comp hproj hmap
    simpa [Function.comp_def, iteratedDerivWithin_zero] using this
  have cG1 : ContinuousOn (fun q : (Par × ℝ) × ℝ => derivWithin (F.G 0 q.1.1) (Icc 0 F.L) q.2) S := by
    have := (hreg.1.2 1 (by norm_num)).comp hproj hmap
    simpa [Function.comp_def, iteratedDerivWithin_one] using this
  have cB : ContinuousOn (fun q : (Par × ℝ) × ℝ => F.B 0 q.1.1 q.2) S := by
    have := (hreg.2.2 0 (by norm_num)).comp hproj hmap
    simpa [Function.comp_def, iteratedDerivWithin_zero] using this
  have cB1 : ContinuousOn (fun q : (Par × ℝ) × ℝ => derivWithin (F.B 0 q.1.1) (Icc 0 F.L) q.2) S := by
    have := (hreg.2.2 1 (by norm_num)).comp hproj hmap
    simpa [Function.comp_def, iteratedDerivWithin_one] using this
  have c2 : ContinuousOn (fun q : (Par × ℝ) × ℝ => q.2) S := continuousOn_snd
  have cX : ContinuousOn (fun q : (Par × ℝ) × ℝ => q.1.2) S := (continuous_snd.comp continuous_fst).continuousOn
  unfold bulkTder
  exact (continuousOn_const.mul (((continuousOn_const.sub (continuousOn_const.mul c2)).mul cG).add
    ((c2.mul (continuousOn_const.sub c2)).mul cG1))).add ((continuousOn_const.mul (cX.sub cB)).mul cB1)

lemma bulkTder_slice_continuousOn {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi : ℝ} (hreg : PrincipalReg F K 4)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) :
    ContinuousOn (bulkTder F μ X) (Icc 0 F.L) := by
  have := (bulkTder_continuousOn (Jlo := Jlo) (Jhi := Jhi) hreg).comp
    (f := fun v : ℝ => ((μ, X), v)) (by fun_prop : Continuous _).continuousOn
    (fun v hv => ⟨⟨hμ, hX⟩, hv⟩)
  exact this

/-- FTC for `Tfun` on a segment of `[0, L]`, in either order. -/
lemma Tfun_ftc {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi : ℝ} (hreg : PrincipalReg F K 4)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) {a b : ℝ} (ha : a ∈ Icc 0 F.L) (hb : b ∈ Icc 0 F.L) :
    ∫ x in a..b, bulkTder F μ X x = Tfun F.L (F.G 0 μ) (F.B 0 μ) X b - Tfun F.L (F.G 0 μ) (F.B 0 μ) X a := by
  have key : ∀ a b : ℝ, a ∈ Icc 0 F.L → b ∈ Icc 0 F.L → a ≤ b →
      ∫ x in a..b, bulkTder F μ X x = Tfun F.L (F.G 0 μ) (F.B 0 μ) X b - Tfun F.L (F.G 0 μ) (F.B 0 μ) X a := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ Icc 0 F.L := Icc_subset_Icc ha.1 hb.2
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab ?_ ?_ ?_
    · exact fun x hx => (hasDerivWithinAt_Tfun hreg hμ X (hsub hx)).continuousWithinAt.mono hsub
    · intro x hx
      have hxI : x ∈ Ioo 0 F.L := ⟨lt_of_le_of_lt ha.1 hx.1, lt_of_lt_of_le hx.2 hb.2⟩
      have := (hasDerivWithinAt_Tfun hreg hμ X (Ioo_subset_Icc_self hxI)).hasDerivAt (Icc_mem_nhds hxI.1 hxI.2)
      exact this.hasDerivWithinAt
    · exact ((bulkTder_slice_continuousOn hreg hμ hX).mono hsub).intervalIntegrable_of_Icc hab
  rcases le_total a b with h | h
  · exact key a b ha hb h
  · rw [intervalIntegral.integral_symm, key b a hb ha h]; ring

/-- Hadamard form: `T(b) - T(a) = (b - a) ∫_0^1 T'(a + t (b - a)) dt`. -/
lemma Tfun_hadamard {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi : ℝ} (hreg : PrincipalReg F K 4)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) {a b : ℝ} (ha : a ∈ Icc 0 F.L) (hb : b ∈ Icc 0 F.L) :
    Tfun F.L (F.G 0 μ) (F.B 0 μ) X b - Tfun F.L (F.G 0 μ) (F.B 0 μ) X a =
      (b - a) * ∫ t in (0 : ℝ)..1, bulkTder F μ X (a + t * (b - a)) := by
  rw [← Tfun_ftc hreg hμ hX ha hb]
  have h := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) (bulkTder F μ X) (b - a) a
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at h
  rw [← h]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  show bulkTder F μ X ((b - a) * t + a) = bulkTder F μ X (a + t * (b - a))
  ring_nf


/-- `T'(u_-) > 0` at the turning point (also at the hard-edge collision `u_- = 0`). -/
lemma bulkTder_uMinus_pos {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) : 0 < bulkTder F μ X (F.uMinus μ X) := by
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have ⟨g, hhypK⟩ := hhyp
  have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
  have hus_lt : F.uMinus μ X < F.L := by linarith [hp.2.1, hgeom.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2]
  rcases hp.1.eq_or_lt with h0 | hpos
  · have hXeq : X = F.B 0 μ 0 := hp.2.2.2.2.2.1.mp h0.symm
    rw [← h0]
    unfold bulkTder
    have hG0 : 0 < F.G 0 μ 0 := lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb 0 ⟨le_rfl, F.L_pos.le⟩)
    rw [hXeq]
    have := F.L_pos
    simp only [mul_zero, sub_zero, zero_mul, add_zero, sub_self]
    positivity
  · have hmem : F.uMinus μ X ∈ Icc 0 F.L := ⟨hp.1, hus_lt.le⟩
    have hd := (hasDerivWithinAt_Tfun hreg hμ X hmem).hasDerivAt (Icc_mem_nhds hpos hus_lt)
    have := hp.2.2.2.2.2.2 hpos
    rw [hd.deriv] at this
    exact this

/-- **Uniform slope bound for `T`** at the turning point: `|T(u; X)| ≥ d |u - u_-|` on `[0, c + σ]`,
uniformly over the bulk block.  (`T = 4E₀ - Q₀² = P₀²(4u - q²)` vanishes simply at `u_-`, also at the hard-edge
collision; the Hadamard quotient `T/(u - u_-) = ∫₀¹ T'(u_- + t(u - u_-)) dt` is jointly continuous and positive.) -/
lemma bulk_T_slope_lb {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) :
    ∃ d : ℝ, 0 < d ∧ ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ),
      d * |u - F.uMinus μ X| ≤ |Tfun F.L (F.G 0 μ) (F.B 0 μ) X u| := by
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have hctop : 0 < c + σ := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  set P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi with hP
  set S : Set ((Par × ℝ) × ℝ) := P ×ˢ Icc 0 (c + σ) with hS
  have hSc : IsCompact S := (hK.prod isCompact_Icc).prod isCompact_Icc
  have hum_c : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) P :=
    bulk_uMinus_continuousOn hhyp hreg2 hband hgeom hoverlap
  have hus_mem : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X ∈ Icc 0 (c + σ) := by
    intro μ hμ X hX
    have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
    exact ⟨hp.1, by linarith [hp.2.1, hgeom.1, hgeom.2.1, hgeom.2.2.1]⟩
  have hsubL : Icc 0 (c + σ) ⊆ Icc 0 F.L := Icc_subset_Icc le_rfl (by linarith [hgeom.2.2.2])
  -- the Hadamard quotient
  let D1 : (Par × ℝ) × ℝ → ℝ := fun q => ∫ t in (0 : ℝ)..1,
    bulkTder F q.1.1 q.1.2 (F.uMinus q.1.1 q.1.2 + t * (q.2 - F.uMinus q.1.1 q.1.2))
  have hD1c : ContinuousOn D1 S := by
    refine continuousOn_integral_Icc_of_continuousOn (S := S) (H := fun q t =>
      bulkTder F q.1.1 q.1.2 (F.uMinus q.1.1 q.1.2 + t * (q.2 - F.uMinus q.1.1 q.1.2))) zero_le_one ?_
    have hus' : ContinuousOn (fun r : ((Par × ℝ) × ℝ) × ℝ => F.uMinus r.1.1.1 r.1.1.2) (S ×ˢ Icc 0 1) := by
      have h1 : ContinuousOn (fun r : ((Par × ℝ) × ℝ) × ℝ => r.1.1) (S ×ˢ Icc 0 1) :=
        (continuous_fst.comp continuous_fst).continuousOn
      exact hum_c.comp h1 (fun r hr => hr.1.1)
    have hu2 : ContinuousOn (fun r : ((Par × ℝ) × ℝ) × ℝ => r.1.2) (S ×ˢ Icc 0 1) :=
      (continuous_snd.comp continuous_fst).continuousOn
    have ht2 : ContinuousOn (fun r : ((Par × ℝ) × ℝ) × ℝ => r.2) (S ×ˢ Icc 0 1) := continuous_snd.continuousOn
    have h11 : ContinuousOn (fun r : ((Par × ℝ) × ℝ) × ℝ => r.1.1) (S ×ˢ Icc 0 1) :=
      (continuous_fst.comp continuous_fst).continuousOn
    have harg : ContinuousOn (fun r : ((Par × ℝ) × ℝ) × ℝ =>
        (r.1.1, F.uMinus r.1.1.1 r.1.1.2 + r.2 * (r.1.2 - F.uMinus r.1.1.1 r.1.1.2))) (S ×ˢ Icc 0 1) :=
      h11.prodMk (hus'.add (ht2.mul (hu2.sub hus')))
    have hT := bulkTder_continuousOn (F := F) (K := K) (Jlo := Jlo) (Jhi := Jhi) hreg
    have hmaps : MapsTo (fun r : ((Par × ℝ) × ℝ) × ℝ =>
        (r.1.1, F.uMinus r.1.1.1 r.1.1.2 + r.2 * (r.1.2 - F.uMinus r.1.1.1 r.1.1.2))) (S ×ˢ Icc 0 1)
        ((K ×ˢ Icc Jlo Jhi) ×ˢ Icc 0 F.L) := by
      intro r hr
      obtain ⟨⟨hq1, hq2⟩, ht⟩ := hr
      have hu1 := hus_mem _ hq1.1 _ hq1.2
      refine ⟨hq1, hsubL ⟨?_, ?_⟩⟩
      · nlinarith only [hu1.1, hq2.1, ht.1, ht.2]
      · nlinarith only [hu1.2, hq2.2, ht.1, ht.2]
    have hcomp := hT.comp harg hmaps
    refine hcomp.congr (fun r _ => ?_)
    rfl
  have hD1pos : ∀ q ∈ S, 0 < D1 q := by
    intro q hq
    obtain ⟨⟨μ, X⟩, u⟩ := q
    obtain ⟨⟨hμ, hX⟩, hu⟩ := hq
    dsimp only at hμ hX hu
    have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
    have hus := hus_mem μ hμ X hX
    have hadam := Tfun_hadamard hreg hμ hX (hsubL hus) (hsubL hu)
    rw [hp.2.2.1, sub_zero] at hadam
    show 0 < ∫ t in (0 : ℝ)..1, bulkTder F μ X (F.uMinus μ X + t * (u - F.uMinus μ X))
    rcases lt_trichotomy u (F.uMinus μ X) with hlt | heq | hgt
    · have hT := hp.2.2.2.1 u ⟨hu.1, hlt⟩
      rw [hadam] at hT
      by_contra hneg
      have hneg := not_lt.mp hneg
      nlinarith only [mul_nonneg_of_nonpos_of_nonpos (sub_neg.mpr hlt).le hneg, hT]
    · simp only [heq, sub_self, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, one_smul]
      exact bulkTder_uMinus_pos hhyp hreg hband hgeom hoverlap hμ hX
    · have hT := hp.2.2.2.2.1 u ⟨hgt, hu.2⟩
      rw [hadam] at hT
      exact (mul_pos_iff_of_pos_left (by linarith)).mp hT
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · exact ⟨1, one_pos, fun μ hμ X hX u hu =>
      ((Set.eq_empty_iff_forall_notMem.mp hSe) ((μ, X), u) ⟨⟨hμ, hX⟩, hu⟩).elim⟩
  obtain ⟨q0, hq0, hmin⟩ := hSc.exists_isMinOn hSne hD1c
  refine ⟨D1 q0, hD1pos q0 hq0, fun μ hμ X hX u hu => ?_⟩
  have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
  have hus := hus_mem μ hμ X hX
  have hadam := Tfun_hadamard hreg hμ hX (hsubL hus) (hsubL hu)
  rw [hp.2.2.1, sub_zero] at hadam
  have hmem : ((μ, X), u) ∈ S := ⟨⟨hμ, hX⟩, hu⟩
  have hge : D1 q0 ≤ D1 ((μ, X), u) := isMinOn_iff.mp hmin _ hmem
  have hpos := hD1pos _ hmem
  rw [hadam, abs_mul, abs_of_pos (show 0 < D1 ((μ, X), u) from hpos)]
  nlinarith only [hge, abs_nonneg (u - F.uMinus μ X)]

end Slope


/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulk_T_slope_lb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulk_T_slope_lb

end FormalResearch.JacobiEigenvectors.Charts
