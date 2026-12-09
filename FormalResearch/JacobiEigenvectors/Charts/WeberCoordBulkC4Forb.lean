module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkC4Base

/-!
# Paper J, Phase III P2a: the forbidden side is `C^4` with jointly continuous jets

Away from the turn, on `u ≤ u_- - x0/2`, the coordinate solves `Ftilde u (ε Y) = Ã(u)` (`eq:tha-matchF`)
with `Ã' = -1/2 - G`, `G = log (q + √(q² - 4u)) - log 2`, `q = ε q_raw`.  The jet calculus gives `Ã`
of order `4` from `q` of order `3`, and `JetFam.implicit` upgrades the `C^3` jets of
`exists_bulk_weber_coord` to `C^4` jets (`lem:smo-budget` (b)).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA

section Forb

variable {Par : Type*} [TopologicalSpace Par]

/-- The forbidden model action as a function on `Fin 3 → ℝ` (slots `(x, ρ, y)` ↦ `Ftilde x y`). -/
def ΦF (z : Fin 3 → ℝ) : ℝ := Ftilde (z 0) (z 2)

/-- The open forbidden region. -/
def WF : Set (Fin 3 → ℝ) := {z | 0 < z 2 ∧ 4 * z 0 < z 2 ^ 2}

lemma isOpen_WF : IsOpen WF :=
  (isOpen_lt continuous_const (continuous_apply 2)).inter
    (isOpen_lt (continuous_const.mul (continuous_apply 0)) ((continuous_apply 2).pow 2))

lemma ΦF_contDiffOn (n : ℕ) : ContDiffOn ℝ n ΦF WF := by
  have h0 : ContDiff ℝ n (fun z : Fin 3 → ℝ => z 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff
  have h2 : ContDiff ℝ n (fun z : Fin 3 → ℝ => z 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff
  refine ContDiffOn.comp (g := fun p : ℝ × ℝ => Ftilde p.1 p.2) (f := fun z : Fin 3 → ℝ => (z 0, z 2))
    (t := {p : ℝ × ℝ | 0 < p.2 ∧ 4 * p.1 < p.2 ^ 2}) (Ftilde_contDiffOn n)
    (h0.prodMk h2).contDiffOn ?_
  intro z hz
  exact hz

lemma fderiv_ΦF_two {a b c : ℝ} (hc : 0 < c) (h4 : 4 * a < c ^ 2) :
    fderiv ℝ ΦF ![a, b, c] (Pi.single 2 1) = (1 / 2) * Real.sqrt (c ^ 2 - 4 * a) := by
  have hmem : (![a, b, c] : Fin 3 → ℝ) ∈ WF := ⟨hc, h4⟩
  have hdΦ : DifferentiableAt ℝ ΦF ![a, b, c] :=
    ((ΦF_contDiffOn 1).contDiffAt (isOpen_WF.mem_nhds hmem)).differentiableAt one_ne_zero
  exact fderiv_pi_single_two hdΦ (hasDerivAt_Ftilde_z hc h4)

/-- The forbidden-collar integrand `G(s) = log (q + √(q² - 4 s)) - log 2` as a jet family. -/
lemma bulkForbG_jets {F : SymbolFamily Par} {S : Set (Par × ℝ)} {J : Set ℝ} {n : ℕ}
    (hJ : UniqueDiffOn ℝ J) (hq : JetFam S J n (fun p u => bulkForbQ F p u))
    (hmem : ∀ p ∈ S, ∀ u ∈ J, 0 < bulkForbQ F p u ∧ 4 * u < bulkForbQ F p u ^ 2) :
    JetFam S J n (fun p u => bulkForbG F p u) := by
  let Θ : (Fin 2 → ℝ) → ℝ := fun z => Real.log (z 1 + Real.sqrt (z 1 ^ 2 - 4 * z 0)) - Real.log 2
  let W : Set (Fin 2 → ℝ) := {z | 0 < z 1 ∧ 4 * z 0 < z 1 ^ 2}
  have hW : IsOpen W :=
    (isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt (continuous_const.mul (continuous_apply 0)) ((continuous_apply 1).pow 2))
  have hΘ : ContDiffOn ℝ n Θ W := by
    have h0 : ContDiff ℝ n (fun z : Fin 2 → ℝ => z 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff
    have h1 : ContDiff ℝ n (fun z : Fin 2 → ℝ => z 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff
    refine ContDiffOn.comp (g := fun p : ℝ × ℝ => Real.log (p.2 + Real.sqrt (p.2 ^ 2 - 4 * p.1)) - Real.log 2)
      (f := fun z : Fin 2 → ℝ => (z 0, z 1)) (t := {p : ℝ × ℝ | 0 < p.2 ∧ 4 * p.1 < p.2 ^ 2})
      (log_add_sqrt_sub_four_contDiffOn n) (h0.prodMk h1).contDiffOn ?_
    intro z hz
    exact hz
  let φ : Fin 2 → (Par × ℝ) → ℝ → ℝ := ![fun _ u => u, fun p u => bulkForbQ F p u]
  have hφ : ∀ i, JetFam S J n (φ i) := by
    intro i; fin_cases i
    · exact JetFam.id hJ n
    · exact hq
  have hm : ∀ p ∈ S, ∀ u ∈ J, (fun i => φ i p u) ∈ W := fun p hp u hu => ⟨(hmem p hp u hu).1, (hmem p hp u hu).2⟩
  exact (JetFam.comp hJ n hW hΘ hφ hm).congr fun p hp u hu => rfl

omit [TopologicalSpace Par] in
/-- Derivative of `Ã(u) = C + (uc - u)/2 + ∫_u^{uc} G` is `-1/2 - G(u)` for a continuous `G`. -/
lemma hasDerivAt_bulkForbAtilde {F : SymbolFamily Par} {x0 : ℝ} {p : Par × ℝ} {εL : ℝ}
    (hG : ContinuousOn (bulkForbG F p) (Icc (-εL) (F.uMinus p.1 p.2 - x0 / 3))) {u : ℝ}
    (hu : u ∈ Ioo (-εL) (F.uMinus p.1 p.2 - x0 / 3)) :
    HasDerivAt (bulkForbAtilde F x0 p) (-(1 / 2) - bulkForbG F p u) u := by
  set uc := F.uMinus p.1 p.2 - x0 / 3 with huc
  have hint : IntervalIntegrable (bulkForbG F p) volume u uc :=
    (hG.mono (uIcc_subset_Icc ⟨hu.1.le, hu.2.le⟩ ⟨by linarith [hu.1, hu.2], le_rfl⟩)).intervalIntegrable
  have hGo : ContinuousOn (bulkForbG F p) (Ioo (-εL) uc) := hG.mono Ioo_subset_Icc_self
  have h1 : HasDerivAt (fun v => ∫ s in v..uc, bulkForbG F p s) (-bulkForbG F p u) u :=
    intervalIntegral.integral_hasDerivAt_left hint (hGo.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hGo.continuousAt (isOpen_Ioo.mem_nhds hu))
  have h2 : HasDerivAt (fun v : ℝ => (1 / 2 : ℝ) * (uc - v)) (-(1 / 2)) u := by
    have := ((hasDerivAt_id u).const_sub uc).const_mul (1 / 2 : ℝ)
    simpa using this
  have h3 := ((hasDerivAt_const u (Fmod uc (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 uc) -
    (1 / 2) * (uc * Real.log uc))).add h2).add h1
  refine h3.congr_deriv (by ring) |>.congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun v => rfl

/-- **The forbidden side is `C^4`.**  Away from the turn on `u ≤ u_- - x0/2`, `Y` is a jet family of order
`4` on windows `Jloc` (`eq:tha-matchF`, `lem:smo-budget` (b)). -/
theorem bulk_forb_jets {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ x0 : ℝ}
    {η : Par × ℝ → ℝ → ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hx0_pos : 0 < x0)
    (hglue : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), |u - F.uMinus μ X| < x0 →
      bulkWeberY F μ X u = 2 * bulkRho F μ X + (u - F.uMinus μ X) * η (μ, X) (u - F.uMinus μ X))
    (hη_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => η q.1 q.2) ((K ×ˢ Icc Jlo Jhi) ×ˢ Ioo (-x0) x0))
    (hY_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkWeberY F q.1.1 q.1.2 q.2)
      ((K ×ˢ Icc Jlo Jhi) ×ˢ Icc 0 (c + σ)))
    (hY_cd : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ContDiffOn ℝ 3 (bulkWeberY F μ X) (Icc 0 (c + σ))) :
    ∀ p0 ∈ K ×ˢ Icc Jlo Jhi, ∀ u0 ∈ Icc 0 (c + σ), u0 < F.uMinus p0.1 p0.2 - x0 / 2 →
      ∃ ε > 0, ∃ S ∈ 𝓝[K ×ˢ Icc Jlo Jhi] p0,
        JetFam S (Jloc (c + σ) u0 ε) 4 (fun p u => bulkWeberY F p.1 p.2 u) := by
  intro p0 hp0 u0 hu0 hlt
  obtain ⟨εL, hεL_pos, hεL_le, hε_pm, hε_c, hqEps_c, hqEps_pos, hAtilde_c, hAtilde_eq⟩ :=
    bulk_forb_Atilde_setup hK hhyp hreg hband hgeom hoverlap hx0_pos hglue hη_c
  set P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi with hP
  set T : ℝ := c + σ with hT
  have hTpos : 0 < T := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have hum_c : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) P :=
    bulk_uMinus_continuousOn hhyp hreg2 hband hgeom hoverlap
  set um0 : ℝ := F.uMinus p0.1 p0.2 with hum0
  set d : ℝ := um0 - x0 / 2 - u0 with hd
  have hdpos : 0 < d := by linarith
  refine ⟨d / 4, by positivity, {p | p ∈ P ∧ F.uMinus p.1 p.2 ∈ Ioo (um0 - d / 4) (um0 + d / 4)}, ?_, ?_⟩
  · have hev : ∀ᶠ p in 𝓝[P] p0, F.uMinus p.1 p.2 ∈ Ioo (um0 - d / 4) (um0 + d / 4) :=
      (hum_c p0 hp0).eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [self_mem_nhdsWithin, hev] with p hp1 hp2 using ⟨hp1, hp2⟩
  set S : Set (Par × ℝ) := {p | p ∈ P ∧ F.uMinus p.1 p.2 ∈ Ioo (um0 - d / 4) (um0 + d / 4)} with hS
  have hSP : S ⊆ P := fun p hp => hp.1
  set J : Set ℝ := Jloc T u0 (d / 4) with hJdef
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Jloc hTpos hu0 (by positivity)
  have hJsub : J ⊆ Icc 0 T := Jloc_subset T u0 (d / 4)
  -- location facts
  have hum_lb : ∀ p ∈ S, x0 / 2 ≤ F.uMinus p.1 p.2 := fun p hp => by
    have := hp.2.1; linarith [hu0.1]
  have hgap : ∀ p ∈ S, ∀ u ∈ J, u + (d / 2 + x0 / 6) ≤ F.uMinus p.1 p.2 - x0 / 3 := by
    intro p hp u hu
    rw [hJdef, Jloc_eq] at hu
    have h1 := hu.2.2
    have h2 := hp.2.1
    linarith
  have hu_ge : ∀ u ∈ J, 0 ≤ u := fun u hu => (hJsub hu).1
  have hPF : ∀ p ∈ S, p ∈ {p : Par × ℝ | p ∈ P ∧ x0 / 2 ≤ F.uMinus p.1 p.2} := fun p hp => ⟨hp.1, hum_lb p hp⟩
  have hε_sq : ∀ p ∈ S, bulkEps F p.1 p.2 ^ 2 = 1 := fun p hp => by
    rcases hε_pm p (hPF p hp) with h | h <;> simp [h]
  have hεc : ContinuousOn (fun p : Par × ℝ => bulkEps F p.1 p.2) S := hε_c.mono hPF
  -- jets of `q_raw` and the forbidden `q`
  have hq3 : JetFam S J 3 (fun p u => bulkQRaw F p.1 p.2 u) :=
    ((bulkQRaw_jets (Jlo := Jlo) (Jhi := Jhi) (r := 4) hhyp hreg hgeom).mono_order (by norm_num)
      |>.mono_set hSP).restrict (uniqueDiffOn_Icc hTpos) hJ hJsub
  have hQ3 : JetFam S J 3 (fun p u => bulkForbQ F p u) := by
    refine (JetFam.mul hJ 3 (JetFam.const hJ (c := fun p : Par × ℝ => bulkEps F p.1 p.2) hεc 3) hq3).congr
      fun p hp u hu => ?_
    show bulkEps F p.1 p.2 * bulkQRaw F p.1 p.2 u = bulkEps F p.1 p.2 * bulkQExt F p.1 p.2 u
    unfold bulkQExt; rw [hestenes4_of_nonneg _ (hu_ge u hu)]
  have hmemQ : ∀ p ∈ S, ∀ u ∈ J, 0 < bulkForbQ F p u ∧ 4 * u < bulkForbQ F p u ^ 2 := by
    intro p hp u hu
    exact hqEps_pos p (hPF p hp) u ⟨by linarith [hu_ge u hu, hεL_pos], by linarith [hgap p hp u hu, hd, hdpos, hx0_pos]⟩
  have hG3 : JetFam S J 3 (fun p u => bulkForbG F p u) := bulkForbG_jets hJ hQ3 hmemQ
  -- continuity of `G` on `[-εL, uc]`
  have hGc : ∀ p ∈ S, ContinuousOn (bulkForbG F p) (Icc (-εL) (F.uMinus p.1 p.2 - x0 / 3)) := by
    intro p hp
    have hsub : Icc (-εL) (F.uMinus p.1 p.2 - x0 / 3) ⊆ Icc (-(T / 16)) T := by
      refine Icc_subset_Icc (by linarith) ?_
      have := (bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp.1.1 hp.1.2).2.1
      linarith [hgeom.2.1, hgeom.2.2.1]
    have hQc : ContinuousOn (bulkForbQ F p) (Icc (-εL) (F.uMinus p.1 p.2 - x0 / 3)) :=
      (hqEps_c.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hPF p hp, hsub hs⟩))
    have hpos : ∀ s ∈ Icc (-εL) (F.uMinus p.1 p.2 - x0 / 3), 0 < bulkForbQ F p s ∧ 4 * s < bulkForbQ F p s ^ 2 :=
      fun s hs => hqEps_pos p (hPF p hp) s hs
    unfold bulkForbG
    refine ContinuousOn.sub (ContinuousOn.log (hQc.add (ContinuousOn.sqrt ((hQc.pow 2).sub
      (continuousOn_const.mul continuousOn_id)))) fun s hs => ?_) continuousOn_const
    have h1 := (hpos s hs).1
    have h2 := Real.sqrt_nonneg (bulkForbQ F p s ^ 2 - 4 * s)
    exact (by linarith : 0 < bulkForbQ F p s + Real.sqrt (bulkForbQ F p s ^ 2 - 4 * s)).ne'
  have hAd : ∀ p ∈ S, ∀ u ∈ J, HasDerivAt (bulkForbAtilde F x0 p) (-(1 / 2) - bulkForbG F p u) u := by
    intro p hp u hu
    exact hasDerivAt_bulkForbAtilde (hGc p hp)
      ⟨by linarith [hu_ge u hu, hεL_pos], by linarith [hgap p hp u hu, hdpos, hx0_pos]⟩
  have hA : JetFam S J 4 (fun p u => bulkForbAtilde F x0 p u) := by
    refine JetFam.of_deriv hJ ?_ (fun p hp u hu => (hAd p hp u hu).differentiableAt.differentiableWithinAt) ?_
    · refine hAtilde_c.mono ?_
      rintro ⟨p, u⟩ ⟨hp, hu⟩
      exact ⟨⟨hPF p hp, ⟨by linarith [hu_ge u hu, hεL_pos], (hJsub hu).2⟩⟩, by linarith [hgap p hp u hu, hdpos, hx0_pos]⟩
    · refine ((JetFam.const hJ (c := fun _ : Par × ℝ => -(1 / 2 : ℝ)) continuousOn_const 3).sub hJ hG3).congr
        fun p hp u hu => ?_
      exact ((hAd p hp u hu).hasDerivWithinAt.derivWithin (hJ u hu)).symm
  -- the coordinate `ε Y`
  have hy1 : ∀ p ∈ S, ContDiffOn ℝ 1 (fun u => bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) J := fun p hp =>
    contDiffOn_const.mul (((hY_cd p.1 hp.1.1 p.2 hp.1.2).of_le (by norm_num)).mono hJsub)
  have hy0 : JetFam S J 0 (fun p u => bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) := by
    refine ⟨fun p hp => contDiffOn_zero.mpr (hy1 p hp).continuousOn, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this
    simp only [iteratedDerivWithin_zero]
    exact (hεc.comp continuousOn_fst (fun (w : (Par × ℝ) × ℝ) (hw : w ∈ S ×ˢ J) => hw.1)).mul
      (hY_c.mono (prod_mono hSP hJsub))
  have hAF : ∀ p ∈ S, ∀ u ∈ J, 2 * Real.sqrt u < bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u := by
    intro p hp u hu
    have hult : u < F.uMinus p.1 p.2 := by linarith [hgap p hp u hu, hdpos, hx0_pos]
    have hApos := bulkAF_pos hhyp hreg hband hgeom hoverlap hp.1.1 hp.1.2 (hu_ge u hu) hult
    exact (bulkEps_mul_bulkWeberY_forb (hε_sq p hp) (hu_ge u hu) hult hApos).1
  have hmem : ∀ p ∈ S, ∀ u ∈ J,
      (![u - (fun _ : Par × ℝ => (0 : ℝ)) p, (fun _ : Par × ℝ => (0 : ℝ)) p,
        bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u] : Fin 3 → ℝ) ∈ WF := by
    intro p hp u hu
    have h := hAF p hp u hu
    have hs0 : 0 ≤ 2 * Real.sqrt u := by positivity
    have h4 : 4 * u = (2 * Real.sqrt u) ^ 2 := by rw [mul_pow, Real.sq_sqrt (hu_ge u hu)]; ring
    refine ⟨by simpa using lt_of_le_of_lt hs0 h, ?_⟩
    simp only [sub_zero]
    show 4 * u < (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) ^ 2
    rw [h4]; exact pow_lt_pow_left₀ h hs0 two_ne_zero
  have heq : ∀ p ∈ S, ∀ u ∈ J,
      ΦF ![u - (fun _ : Par × ℝ => (0 : ℝ)) p, (fun _ : Par × ℝ => (0 : ℝ)) p,
        bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u] = bulkForbAtilde F x0 p u := by
    intro p hp u hu
    have := hAtilde_eq p (hPF p hp) u ⟨hu_ge u hu, by linarith [hgap p hp u hu, hdpos, hx0_pos]⟩
    simpa [ΦF] using this
  have hne : ∀ p ∈ S, ∀ u ∈ J,
      fderiv ℝ ΦF ![u - (fun _ : Par × ℝ => (0 : ℝ)) p, (fun _ : Par × ℝ => (0 : ℝ)) p,
        bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u] (Pi.single 2 1) ≠ 0 := by
    intro p hp u hu
    have hm := hmem p hp u hu
    have hm' : 0 < bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u ∧
        4 * u < (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) ^ 2 := by simpa [WF] using hm
    simp only [sub_zero]
    rw [fderiv_ΦF_two (b := 0) hm'.1 hm'.2]
    have := Real.sqrt_pos.mpr (sub_pos.mpr hm'.2)
    intro h; linarith
  have hy := JetFam.implicit hJ isOpen_WF (ΦF_contDiffOn 5) (s := fun _ => 0) (ρ := fun _ => 0)
    continuousOn_const continuousOn_const hA hy1 hy0 hmem heq hne
  refine (JetFam.mul hJ 4 (JetFam.const hJ (c := fun p : Par × ℝ => bulkEps F p.1 p.2) hεc 4) hy).congr
    fun p hp u hu => ?_
  have := hε_sq p hp
  show bulkEps F p.1 p.2 * (bulkEps F p.1 p.2 * bulkWeberY F p.1 p.2 u) = bulkWeberY F p.1 p.2 u
  rw [← mul_assoc, ← sq, this, one_mul]

end Forb

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulk_forb_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulk_forb_jets

end FormalResearch.JacobiEigenvectors.Charts
