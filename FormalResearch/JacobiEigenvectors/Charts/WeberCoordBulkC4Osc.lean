module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkC4Base

/-!
# Paper J, Phase III P2a: the oscillatory side is `C^4` with jointly continuous jets

On the window `u ≥ u_- + δ` the coordinate solves `Omod u (Y u) = Θ_L(u)` (`eq:tha-matchO`) with
`Θ_L' = arccos (q / (2 √u))`; the implicit bootstrap `JetFam.implicit` upgrades the `C^3` jets of
`exists_bulk_weber_coord` to `C^4` jets, jointly continuous in `(μ, X, u)` (`lem:smo-budget` (b)).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA

section Theta

variable {Par : Type*} [TopologicalSpace Par]

/-- The integrand of `thetaL` is continuous on `(0, L)`. -/
lemma thetaL_integrand_continuousOn {F : SymbolFamily Par} {K : Set Par} (hhyp : HypOn F K) {μ : Par}
    (hμ : μ ∈ K) (hG : ContinuousOn (F.G 0 μ) (Icc 0 F.L)) (hB : ContinuousOn (F.B 0 μ) (Icc 0 F.L))
    (X : ℝ) :
    ContinuousOn (fun v => Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))))
      (Ioo 0 F.L) := by
  have hsub : Ioo 0 F.L ⊆ Icc 0 F.L := Ioo_subset_Icc_self
  refine Real.continuous_arccos.comp_continuousOn ?_
  refine (continuousOn_const.sub (hB.mono hsub)).div ?_ ?_
  · refine continuousOn_const.mul (ContinuousOn.sqrt ?_)
    unfold E0
    exact ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (hG.mono hsub))
  · intro v hv
    have hGpos := bulk_G_pos hhyp hμ (hsub hv)
    have : 0 < E0 F.L (F.G 0 μ) v := by
      unfold E0
      have : 0 < F.L - v := by linarith [hv.2]
      have := hv.1
      positivity
    positivity

/-- `thetaL` has the derivative `arccos ((X - B_0)/(2 √E_0))` at every `s ∈ (0, L)`. -/
lemma hasDerivAt_thetaL_of_hyp {F : SymbolFamily Par} {K : Set Par} (hhyp : HypOn F K) {μ : Par}
    (hμ : μ ∈ K) (hG : ContinuousOn (F.G 0 μ) (Icc 0 F.L)) (hB : ContinuousOn (F.B 0 μ) (Icc 0 F.L))
    (X : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 F.L) :
    HasDerivAt (thetaL F.L (F.G 0 μ) (F.B 0 μ) X)
      (Real.arccos ((X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s)))) s := by
  have hcont := thetaL_integrand_continuousOn hhyp hμ hG hB X
  have hint : IntervalIntegrable
      (fun v => Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) volume 0 s := by
    have hc : ContinuousOn
        (fun v => Real.arccos ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) (Ioc 0 s) :=
      hcont.mono (fun v hv => ⟨hv.1, lt_of_le_of_lt hv.2 hs.2⟩)
    exact ⟨IntegrableOn.of_bound (isCompact_Icc.measure_lt_top.trans_le' (measure_mono Ioc_subset_Icc_self))
      (hc.aestronglyMeasurable measurableSet_Ioc) Real.pi (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi _),
      by rw [Ioc_eq_empty_of_le hs.1.le]; exact integrableOn_empty⟩
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo s hs) (hcont.continuousAt (isOpen_Ioo.mem_nhds hs))

/-- On `u > 0` the integrand equals `arccos (q / (2 √u))`. -/
lemma thetaL_integrand_eq {F : SymbolFamily Par} {K : Set Par} (hhyp : HypOn F K) {μ : Par}
    (hμ : μ ∈ K) (X : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 F.L) :
    Real.arccos ((X - F.B 0 μ s) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) s))) =
      Real.arccos (bulkQRaw F μ X s / (2 * Real.sqrt s)) := by
  rw [bulkQRaw_div_two_sqrt hs.1 (mul_pos (by linarith [hs.2]) (bulk_G_pos hhyp hμ (Ioo_subset_Icc_self hs)))]

/-- `thetaL` is a jet family one order above `q`. -/
lemma thetaL_jets {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi : ℝ} {r n : ℕ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K r) {S : Set (Par × ℝ)} (hS : S ⊆ K ×ˢ Icc Jlo Jhi)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hJL : J ⊆ Ioo 0 F.L)
    (hq : JetFam S J n (fun p u => bulkQRaw F p.1 p.2 u))
    (hT : ∀ p ∈ S, ∀ u ∈ J, bulkQRaw F p.1 p.2 u ^ 2 < 4 * u)
    (hθc : ContinuousOn (fun w : (Par × ℝ) × ℝ => thetaL F.L (F.G 0 w.1.1) (F.B 0 w.1.1) w.1.2 w.2)
      (S ×ˢ J)) :
    JetFam S J (n + 1) (fun p u => thetaL F.L (F.G 0 p.1) (F.B 0 p.1) p.2 u) := by
  have hder : ∀ p ∈ S, ∀ u ∈ J, HasDerivAt (thetaL F.L (F.G 0 p.1) (F.B 0 p.1) p.2)
      (Real.arccos (bulkQRaw F p.1 p.2 u / (2 * Real.sqrt u))) u := by
    intro p hp u hu
    have hp' := hS hp
    have := hasDerivAt_thetaL_of_hyp hhyp hp'.1 (hreg.1.1 p.1 hp'.1).continuousOn
      (hreg.2.1 p.1 hp'.1).continuousOn p.2 (hJL hu)
    rwa [thetaL_integrand_eq hhyp hp'.1 p.2 (hJL hu)] at this
  refine JetFam.of_deriv hJ hθc (fun p hp u hu => (hder p hp u hu).differentiableAt.differentiableWithinAt) ?_
  let Θ : (Fin 2 → ℝ) → ℝ := fun z => Real.arccos (z 1 / (2 * Real.sqrt (z 0)))
  let W : Set (Fin 2 → ℝ) := {z | 0 < z 0 ∧ z 1 ^ 2 < 4 * z 0}
  have hW : IsOpen W :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt ((continuous_apply 1).pow 2) (continuous_const.mul (continuous_apply 0)))
  have hΘ : ContDiffOn ℝ n Θ W := by
    have h0 : ContDiff ℝ n (fun z : Fin 2 → ℝ => z 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff
    have h1 : ContDiff ℝ n (fun z : Fin 2 → ℝ => z 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff
    have hlin : ContDiff ℝ n (fun z : Fin 2 → ℝ => (z 0, z 1)) := h0.prodMk h1
    refine ContDiffOn.comp (g := fun p : ℝ × ℝ => Real.arccos (p.2 / (2 * Real.sqrt p.1)))
      (f := fun z : Fin 2 → ℝ => (z 0, z 1)) (t := {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < 4 * p.1})
      (arccos_div_two_sqrt_contDiffOn n) hlin.contDiffOn ?_
    intro z hz
    exact hz
  let φ : Fin 2 → (Par × ℝ) → ℝ → ℝ := ![fun _ u => u, fun p u => bulkQRaw F p.1 p.2 u]
  have hφ : ∀ i, JetFam S J n (φ i) := by
    intro i; fin_cases i
    · exact JetFam.id hJ n
    · exact hq
  have hmem : ∀ p ∈ S, ∀ u ∈ J, (fun i => φ i p u) ∈ W := fun p hp u hu => ⟨(hJL hu).1, hT p hp u hu⟩
  refine (JetFam.comp hJ n hW hΘ hφ hmem).congr fun p hp u hu => ?_
  exact ((hder p hp u hu).hasDerivWithinAt.derivWithin (hJ u hu)).symm

end Theta

section Osc

variable {Par : Type*} [TopologicalSpace Par]

/-- The oscillatory model action as a function on `Fin 3 → ℝ` (slots `(x, ρ, y)` ↦ `Omod x y`). -/
def ΦO (z : Fin 3 → ℝ) : ℝ := Omod (z 0) (z 2)

/-- The open oscillatory region. -/
def WO : Set (Fin 3 → ℝ) := {z | 0 < z 0 ∧ |z 2| < 2 * Real.sqrt (z 0)}

lemma isOpen_WO : IsOpen WO :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (continuous_abs.comp (continuous_apply 2))
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_apply 0))))

lemma ΦO_contDiffOn (n : ℕ) : ContDiffOn ℝ n ΦO WO := by
  have h0 : ContDiff ℝ n (fun z : Fin 3 → ℝ => z 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff
  have h2 : ContDiff ℝ n (fun z : Fin 3 → ℝ => z 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff
  refine ContDiffOn.comp (g := fun p : ℝ × ℝ => Omod p.1 p.2) (f := fun z : Fin 3 → ℝ => (z 0, z 2))
    (t := {p : ℝ × ℝ | 0 < p.1 ∧ |p.2| < 2 * Real.sqrt p.1}) (Omod_contDiffOn n)
    (h0.prodMk h2).contDiffOn ?_
  intro z hz
  exact hz

lemma fderiv_ΦO_two {a b c : ℝ} (ha : 0 < a) (hc : |c| < 2 * Real.sqrt a) :
    fderiv ℝ ΦO ![a, b, c] (Pi.single 2 1) = -(1 / 2) * Real.sqrt (4 * a - c ^ 2) := by
  have hmem : (![a, b, c] : Fin 3 → ℝ) ∈ WO := ⟨ha, hc⟩
  have hdΦ : DifferentiableAt ℝ ΦO ![a, b, c] :=
    ((ΦO_contDiffOn 1).contDiffAt (isOpen_WO.mem_nhds hmem)).differentiableAt one_ne_zero
  exact fderiv_pi_single_two hdΦ (hasDerivAt_Omod_z ha hc)

/-- **The oscillatory side is `C^4`.**  Let `Y = bulkWeberY` be `C^3` and jointly continuous (the output of
`exists_bulk_weber_coord`) with the turn identity `4u - Y² = (u - u_-) Hz`, `Hz ≥ cH > 0`.  Away from the
turn, on `u > u_-`, `Y` is a jet family of order `4` on windows `Jloc`. -/
theorem bulk_osc_jets {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    {cH : ℝ} (hcH : 0 < cH)
    (hturn : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ),
      4 * u - bulkWeberY F μ X u ^ 2 = (u - F.uMinus μ X) * bulkWeberHz F μ X u)
    (hHz : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), cH ≤ bulkWeberHz F μ X u)
    (hY_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkWeberY F q.1.1 q.1.2 q.2)
      ((K ×ˢ Icc Jlo Jhi) ×ˢ Icc 0 (c + σ)))
    (hY_cd : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ContDiffOn ℝ 3 (bulkWeberY F μ X) (Icc 0 (c + σ))) :
    ∀ p0 ∈ K ×ˢ Icc Jlo Jhi, ∀ u0 ∈ Icc 0 (c + σ), F.uMinus p0.1 p0.2 < u0 →
      ∃ ε > 0, ∃ S ∈ 𝓝[K ×ˢ Icc Jlo Jhi] p0,
        JetFam S (Jloc (c + σ) u0 ε) 4 (fun p u => bulkWeberY F p.1 p.2 u) := by
  intro p0 hp0 u0 hu0 hlt
  set P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi with hP
  set T : ℝ := c + σ with hT
  have hTpos : 0 < T := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have hum_c : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) P :=
    bulk_uMinus_continuousOn hhyp hreg2 hband hgeom hoverlap
  set d : ℝ := u0 - F.uMinus p0.1 p0.2 with hd
  have hdpos : 0 < d := by linarith
  refine ⟨d / 4, by positivity, {p | p ∈ P ∧ F.uMinus p.1 p.2 ∈
    Ioo (F.uMinus p0.1 p0.2 - d / 4) (F.uMinus p0.1 p0.2 + d / 4)}, ?_, ?_⟩
  · have hev : ∀ᶠ p in 𝓝[P] p0, F.uMinus p.1 p.2 ∈
        Ioo (F.uMinus p0.1 p0.2 - d / 4) (F.uMinus p0.1 p0.2 + d / 4) :=
      (hum_c p0 hp0).eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [self_mem_nhdsWithin, hev] with p hp1 hp2 using ⟨hp1, hp2⟩
  set S : Set (Par × ℝ) := {p | p ∈ P ∧ F.uMinus p.1 p.2 ∈
    Ioo (F.uMinus p0.1 p0.2 - d / 4) (F.uMinus p0.1 p0.2 + d / 4)} with hS
  have hSP : S ⊆ P := fun p hp => hp.1
  have hJ0 : UniqueDiffOn ℝ (Jloc T u0 (d / 4)) := uniqueDiffOn_Jloc hTpos hu0 (by positivity)
  have hJ0sub : Jloc T u0 (d / 4) ⊆ Icc 0 T := Jloc_subset T u0 (d / 4)
  -- pointwise facts on `S × J0`
  have hgap : ∀ p ∈ S, ∀ u ∈ Jloc T u0 (d / 4), d / 2 ≤ u - F.uMinus p.1 p.2 := by
    intro p hp u hu
    rw [Jloc_eq] at hu
    have h1 := hu.2.1
    have h2 := hp.2.2
    linarith
  have hprops : ∀ p ∈ S, 0 ≤ F.uMinus p.1 p.2 := fun p hp =>
    (bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp.1.1 hp.1.2).1
  have hpos : ∀ p ∈ S, ∀ u ∈ Jloc T u0 (d / 4), 0 < u := fun p hp u hu => by
    linarith [hgap p hp u hu, hprops p hp]
  have hLT : ∀ u ∈ Jloc T u0 (d / 4), u < F.L := fun u hu => by
    linarith [(hJ0sub hu).2, hgeom.2.2.2]
  have hJL : Jloc T u0 (d / 4) ⊆ Ioo 0 F.L := by
    intro u hu
    -- positivity of `u` needs some `p ∈ S`; `p0 ∈ S` (as `u_-(p0) - d/4 < u_-(p0) < u_-(p0) + d/4`)
    have hp0S : p0 ∈ S := ⟨hp0, by constructor <;> linarith⟩
    exact ⟨hpos p0 hp0S u hu, hLT u hu⟩
  have h4 : ∀ p ∈ S, ∀ u ∈ Jloc T u0 (d / 4), cH * (d / 2) ≤ 4 * u - bulkWeberY F p.1 p.2 u ^ 2 := by
    intro p hp u hu
    rw [hturn p.1 hp.1.1 p.2 hp.1.2 u (hJ0sub hu)]
    have := hHz p.1 hp.1.1 p.2 hp.1.2 u (hJ0sub hu)
    have hg := hgap p hp u hu
    have hm := mul_le_mul hg this hcH.le (by linarith)
    linarith
  have hYabs : ∀ p ∈ S, ∀ u ∈ Jloc T u0 (d / 4), |bulkWeberY F p.1 p.2 u| < 2 * Real.sqrt u := by
    intro p hp u hu
    have h1 := h4 p hp u hu
    have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by
      rw [mul_pow, Real.sq_sqrt (hpos p hp u hu).le]; ring
    have hpos' : 0 < 2 * Real.sqrt u := by have := hpos p hp u hu; positivity
    refine abs_lt_of_sq_lt_sq ?_ hpos'.le
    rw [hsq]; nlinarith only [h1, hcH, hdpos]
  -- the jet family `θ`
  have hq : JetFam S (Jloc T u0 (d / 4)) 3 (fun p u => bulkQRaw F p.1 p.2 u) :=
    ((bulkQRaw_jets (Jlo := Jlo) (Jhi := Jhi) (r := 4) hhyp hreg hgeom).mono_order (by norm_num)
      |>.mono_set hSP).restrict (uniqueDiffOn_Icc hTpos) hJ0 hJ0sub
  have hTq : ∀ p ∈ S, ∀ u ∈ Jloc T u0 (d / 4), bulkQRaw F p.1 p.2 u ^ 2 < 4 * u := by
    intro p hp u hu
    have hup := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp.1.1 hp.1.2
    have hTpos' := hup.2.2.2.2.1 u ⟨by linarith [hgap p hp u hu], (hJ0sub hu).2⟩
    have hGpos := bulk_G_pos hhyp hp.1.1 (⟨(hpos p hp u hu).le, (hLT u hu).le⟩ : u ∈ Icc 0 F.L)
    have hLpos : 0 < F.L - u := by linarith [hLT u hu]
    have := four_mul_sub_bulkQRaw_sq (F := F) (μ := p.1) (X := p.2) (u := u) (mul_pos hLpos hGpos)
    have h4' : 0 < 4 * u - bulkQRaw F p.1 p.2 u ^ 2 := by
      rw [this]; exact div_pos hTpos' (mul_pos hLpos hGpos)
    linarith
  have hθc : ContinuousOn (fun w : (Par × ℝ) × ℝ => thetaL F.L (F.G 0 w.1.1) (F.B 0 w.1.1) w.1.2 w.2)
      (S ×ˢ Jloc T u0 (d / 4)) :=
    (thetaL_continuousOn (Jlo := Jlo) (Jhi := Jhi) hhyp hreg hgeom).mono (prod_mono hSP hJ0sub)
  have hA : JetFam S (Jloc T u0 (d / 4)) 4 (fun p u => thetaL F.L (F.G 0 p.1) (F.B 0 p.1) p.2 u) :=
    thetaL_jets (r := 4) (n := 3) hhyp hreg (S := S) (fun p hp => hp.1) hJ0 hJL hq hTq hθc
  -- the coordinate: `C^1` and jointly continuous
  have hy1 : ∀ p ∈ S, ContDiffOn ℝ 1 (bulkWeberY F p.1 p.2) (Jloc T u0 (d / 4)) := fun p hp =>
    ((hY_cd p.1 hp.1.1 p.2 hp.1.2).of_le (by norm_num)).mono hJ0sub
  have hy0 : JetFam S (Jloc T u0 (d / 4)) 0 (fun p u => bulkWeberY F p.1 p.2 u) := by
    refine ⟨fun p hp => contDiffOn_zero.mpr (hy1 p hp).continuousOn, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this
    simp only [iteratedDerivWithin_zero]
    exact hY_c.mono (prod_mono hSP hJ0sub)
  have hmem : ∀ p ∈ S, ∀ u ∈ Jloc T u0 (d / 4),
      (![u - (fun _ : Par × ℝ => (0 : ℝ)) p, (fun _ : Par × ℝ => (0 : ℝ)) p, bulkWeberY F p.1 p.2 u] : Fin 3 → ℝ) ∈ WO := by
    intro p hp u hu
    exact ⟨by simpa using hpos p hp u hu, by simpa using hYabs p hp u hu⟩
  have heq : ∀ p ∈ S, ∀ u ∈ Jloc T u0 (d / 4),
      ΦO ![u - (fun _ : Par × ℝ => (0 : ℝ)) p, (fun _ : Par × ℝ => (0 : ℝ)) p, bulkWeberY F p.1 p.2 u] =
        thetaL F.L (F.G 0 p.1) (F.B 0 p.1) p.2 u := by
    intro p hp u hu
    have hup := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp.1.1 hp.1.2
    have hm := bulkWeberY_matchO hhyp hreg hband hgeom hoverlap hp.1.1 hp.1.2
      (u := u) ⟨by linarith [hgap p hp u hu], (hJ0sub hu).2⟩
    simpa [ΦO, Omod] using hm
  have hne : ∀ p ∈ S, ∀ u ∈ Jloc T u0 (d / 4),
      fderiv ℝ ΦO ![u - (fun _ : Par × ℝ => (0 : ℝ)) p, (fun _ : Par × ℝ => (0 : ℝ)) p, bulkWeberY F p.1 p.2 u]
        (Pi.single 2 1) ≠ 0 := by
    intro p hp u hu
    have hu0' : u - (fun _ : Par × ℝ => (0 : ℝ)) p = u := sub_zero u
    rw [hu0']
    rw [fderiv_ΦO_two (hpos p hp u hu) (hYabs p hp u hu)]
    have : 0 < 4 * u - bulkWeberY F p.1 p.2 u ^ 2 := by
      have := h4 p hp u hu; nlinarith only [this, hcH, hdpos]
    have := Real.sqrt_pos.mpr this
    intro h; linarith
  exact JetFam.implicit hJ0 isOpen_WO (ΦO_contDiffOn 5) (s := fun _ => 0) (ρ := fun _ => 0)
    continuousOn_const continuousOn_const hA hy1 hy0 hmem heq hne

end Osc

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulk_osc_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulk_osc_jets

end FormalResearch.JacobiEigenvectors.Charts
