module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Setting.JacobiFamily
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeber
public import FormalResearch.JacobiEigenvectors.Charts.SoftParabolicCylinder
public import FormalResearch.JacobiEigenvectors.TheoremA.GeometryStatements
public import FormalResearch.JacobiEigenvectors.TheoremA.GeometrySoftUnif
public import FormalResearch.JacobiEigenvectors.TheoremA.StepZeroCore
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordSoftModel

/-!
# Paper J, Phase II (WP3a): the soft-side turning-point-free Weber coordinate `Y_L`

Source: Paper J `thmA.tex` (`eq:tha-YLsoft`), `charts.tex` (`prop:cha-halfrow` (b)),
`app_smooth.tex` Section `sec:smo-rsw` ("The forbidden segment and the hard edge: exact
cancellation of `u log u`", `eq:smo-RS.9`--`eq:smo-RS.13`).

Constructs the turning-point-free Weber coordinate `Y_L(u; X)` on `[0, u_c - eta/2]` from the
standing hypotheses of the family, discharging the soft core coordinate fields `Y`, `Fstar`, `cF`,
`Y_forb`, `matchF_soft`, `Y_le` (`Charts/SoftParabolicCylinder.lean`), together with:
* joint continuity of `(mu, X, u) |-> Y mu X u` on the compact parameter-energy-space domain
  (in particular joint continuity in `(u, X)`, needed for `lamL_cont`);
* `C^3` regularity in `u` on `[0, u_c - eta/2]` with uniform bounds on `|iteratedDerivWithin i|`
  for `i <= 3` over the compact parameter set.

Sections 1–3 (the model actions `Ftilde`, `Fmod`, the implicit-differentiation lemma, the soft action
`softAtilde` and `softWeberY`) are in `WeberCoordSoftModel.lean`, which this file imports; this file
proves the headline `exists_soft_weber_coord`.

The construction uses the exact cancellation of `(1/2) u log u` (`eq:smo-RS.10`--`eq:smo-RS.11`):
`Ftilde(u, z) = Atilde(u)`, where `Ftilde` is real-analytic on `D = {(u, z) | 0 < z, 4 u < z^2}`
with `d_z Ftilde = (1/2) sqrt(z^2 - 4 u) > 0`, and `Atilde` is `C^r` on `[0, u_c - eta/2]` with
no singularity at `u = 0`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

/-- Uniform continuity of `softAtilde` and `softA` on `softDomain`, and `C^3` regularity in `u`
for `softWeberY` (WP3a headline theorem, `eq:tha-YLsoft`, `prop:cha-halfrow` (b)). -/
theorem exists_soft_weber_coord {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hR : PrincipalReg F K 3)
    {η δ0 Fstar : ℝ} (hη : 0 < η) (hδ0 : 0 < δ0) (hFstar : 0 < Fstar)
    (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (huc_in : ∀ μ ∈ K, 0 < uc μ - η / 2 ∧ uc μ - η / 2 < F.L)
    (hgeom : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
      Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0 ∧ 0 < X - F.B 0 μ u) :
    ∃ (Y : Par → ℝ → ℝ → ℝ) (cF CY C3 : ℝ), 0 < cF ∧ 0 ≤ CY ∧ 0 ≤ C3 ∧
      (∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
        4 * u + cF ≤ Y μ X u ^ 2 ∧ 0 < Y μ X u) ∧
      (∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
        Y μ X u ≤ CY) ∧
      (∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
        (∫ v in u..(Y μ X u ^ 2 / 4), arccoshR (Y μ X u / (2 * Real.sqrt v))) =
          Fstar + ∫ v in u..(uc μ - η / 2), arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) ∧
      ContinuousOn (fun p : Par × ℝ × ℝ => Y p.1 p.2.1 p.2.2) (softDomain F K uc η δ0) ∧
      (∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 →
        ContDiffOn ℝ 3 (Y μ X) (Icc 0 (uc μ - η / 2)) ∧
        ∀ i ≤ 3, ∀ u ∈ Icc 0 (uc μ - η / 2),
          |iteratedDerivWithin i (Y μ X) (Icc 0 (uc μ - η / 2)) u| ≤ C3) := by
  have hR2 : PrincipalReg F K 2 :=
    ⟨⟨fun μ hμ => (hR.1.1 μ hμ).of_le (by norm_num), fun i hi => hR.1.2 i (by omega)⟩,
     ⟨fun μ hμ => (hR.2.1 μ hμ).of_le (by norm_num), fun i hi => hR.2.2 i (by omega)⟩⟩
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  have hhi_cont : ContinuousOn F.bandHi K := continuousOn_bandHi_of_uc F hR2 uc huc_cont huc_spec
  have hDom : IsCompact (softDomain F K uc η δ0) :=
    isCompact_softDomain F hK uc η δ0 huc_cont hhi_cont huc_in
  obtain ⟨g, hHg⟩ := hH
  -- Step 1: Uniform bounds on `softPhysA` and `softA` on `softDomain`
  set Y := softWeberY F uc η Fstar
  -- `G0` and `B0` continuity on `K × [0, L]`
  have hG0c : ContinuousOn (fun p : Par × ℝ => F.G 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
    simpa only [iteratedDerivWithin_zero] using hR.1.2 0 (by norm_num)
  have hB0c : ContinuousOn (fun p : Par × ℝ => F.B 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
    simpa only [iteratedDerivWithin_zero] using hR.2.2 0 (by norm_num)
  have hGpos : ∀ μ ∈ K, ∀ v ∈ Icc 0 F.L, 0 < F.G 0 μ v := fun μ hμ v hv =>
    lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb v hv)
  -- `softA ≥ Fstar > 0` on `softDomain`
  have hAge : ∀ p ∈ softDomain F K uc η δ0,
      Fstar ≤ softA F.L (F.G 0 p.1) (F.B 0 p.1) Fstar (uc p.1 - η / 2) p.2.1 p.2.2 := by
    rintro ⟨μ, X, u⟩ ⟨hμ, hX, hu0, hu2⟩
    have hu2in := huc_in μ hμ
    exact softA_ge_Fstar hu0 hu2 hu2in.2
      ((hR.1.1 μ hμ).continuousOn.mono (Icc_subset_Icc le_rfl hu2in.2.le))
      ((hR.2.1 μ hμ).continuousOn.mono (Icc_subset_Icc le_rfl hu2in.2.le))
      (fun v hv => hGpos μ hμ v ⟨hv.1, hv.2.trans hu2in.2.le⟩)
      (hgeom μ hμ X hX)
  -- Uniform lower bound `cF > 0` for `Y^2 - 4 u` from `Fmod u Y = softA ≥ Fstar`
  set δmin := min (1 : ℝ) (Fstar / (2 * Real.sqrt (Real.sqrt F.L + 1 / 4)))
  have hδmin_pos : 0 < δmin := by positivity
  set cF := δmin ^ 2
  have hcF_pos : 0 < cF := by positivity
  have hY_forb : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
      4 * u + cF ≤ Y μ X u ^ 2 ∧ 0 < Y μ X u := by
    intro μ hμ X hX u hu
    have hA_ge := hAge (μ, X, u) ⟨hμ, hX, hu⟩
    have hA_pos : 0 < softA F.L (F.G 0 μ) (F.B 0 μ) Fstar (uc μ - η / 2) X u := lt_of_lt_of_le hFstar hA_ge
    obtain ⟨hYgt, hYF⟩ := softWeberY_spec F uc η Fstar hu.1 hA_pos
    have hYpos : 0 < Y μ X u := lt_of_le_of_lt (by positivity) hYgt
    refine ⟨?_, hYpos⟩
    have hle := Fmod_le_delta hu.1 hYgt.le
    set δ := Y μ X u - 2 * Real.sqrt u
    have hδ_pos : 0 < δ := by linarith
    have hδ_ge : δmin ≤ δ := by
      by_contra hlt
      push Not at hlt
      have hδ1 : δ < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
      have hδ2 : δ < Fstar / (2 * Real.sqrt (Real.sqrt F.L + 1 / 4)) := lt_of_lt_of_le hlt (min_le_right _ _)
      have huL : u ≤ F.L := hu.2.trans (huc_in μ hμ).2.le
      have hsqrt_le : Real.sqrt (δ * Real.sqrt u + δ ^ 2 / 4) ≤ Real.sqrt (Real.sqrt F.L + 1 / 4) := by
        apply Real.sqrt_le_sqrt
        have hsu : Real.sqrt u ≤ Real.sqrt F.L := Real.sqrt_le_sqrt huL
        nlinarith only [hδ1, hδ_pos, hsu, Real.sqrt_nonneg u]
      have hprod : δ * Real.sqrt (δ * Real.sqrt u + δ ^ 2 / 4) < Fstar := by
        calc δ * Real.sqrt (δ * Real.sqrt u + δ ^ 2 / 4)
            ≤ δ * Real.sqrt (Real.sqrt F.L + 1 / 4) := mul_le_mul_of_nonneg_left hsqrt_le hδ_pos.le
          _ < (Fstar / (2 * Real.sqrt (Real.sqrt F.L + 1 / 4))) * Real.sqrt (Real.sqrt F.L + 1 / 4) :=
              mul_lt_mul_of_pos_right hδ2 (by positivity)
          _ = Fstar / 2 := by field_simp
          _ < Fstar := by linarith
      linarith only [hA_ge, hYF, hle, hprod]
    have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by rw [mul_pow, Real.sq_sqrt hu.1]; ring
    have hYeq : Y μ X u = 2 * Real.sqrt u + δ := by ring
    rw [hYeq]
    nlinarith only [hδ_ge, hδmin_pos, hsq, Real.sqrt_nonneg u]
  -- Exact integral identity `matchF_soft`
  have hmatch : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
      (∫ v in u..(Y μ X u ^ 2 / 4), arccoshR (Y μ X u / (2 * Real.sqrt v))) =
        Fstar + ∫ v in u..(uc μ - η / 2), arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) := by
    intro μ hμ X hX u hu
    have hA_ge := hAge (μ, X, u) ⟨hμ, hX, hu⟩
    have hA_pos : 0 < softA F.L (F.G 0 μ) (F.B 0 μ) Fstar (uc μ - η / 2) X u := lt_of_lt_of_le hFstar hA_ge
    obtain ⟨hYgt, hYF⟩ := softWeberY_spec F uc η Fstar hu.1 hA_pos
    have hYpos : 0 < Y μ X u := lt_of_le_of_lt (by positivity) hYgt
    have h4u : 4 * u ≤ Y μ X u ^ 2 := by linarith [(hY_forb μ hμ X hX u hu).1]
    rw [integral_arccoshR_eq_Fmod hu.1 hYpos h4u, hYF]
    have hu2in := huc_in μ hμ
    exact softA_eq_integral hu.1 hu.2 hu2in.2
      ((hR.1.1 μ hμ).continuousOn.mono (Icc_subset_Icc le_rfl hu2in.2.le))
      ((hR.2.1 μ hμ).continuousOn.mono (Icc_subset_Icc le_rfl hu2in.2.le))
      (fun v hv => hGpos μ hμ v ⟨hv.1, hv.2.trans hu2in.2.le⟩)
      (hgeom μ hμ X hX)
  -- Step 2: Joint continuity of `softPhysA`, `softAtilde`, and `Y` on `softDomain`
  -- Define the integrand `g(μ, X, s) = log(a(μ, X, s) + sqrt(a(μ, X, s)^2 - s))`
  set gInt : Par × ℝ × ℝ → ℝ := fun p =>
    Real.log (softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2.1 p.2.2 +
      Real.sqrt (softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2.1 p.2.2 ^ 2 - p.2.2))
  have hgInt_cont : ContinuousOn gInt (softDomain F K uc η δ0) := by
    have hu_dom : ContinuousOn (fun p : Par × ℝ × ℝ => p.2.2) (softDomain F K uc η δ0) :=
      (continuous_snd.comp continuous_snd).continuousOn
    have hX_dom : ContinuousOn (fun p : Par × ℝ × ℝ => p.2.1) (softDomain F K uc η δ0) :=
      (continuous_fst.comp continuous_snd).continuousOn
    have hG_dom : ContinuousOn (fun p : Par × ℝ × ℝ => F.G 0 p.1 p.2.2) (softDomain F K uc η δ0) :=
      hG0c.comp (continuousOn_fst.prodMk hu_dom)
        (fun p hp => ⟨hp.1, hp.2.2.1, hp.2.2.2.trans (huc_in p.1 hp.1).2.le⟩)
    have hB_dom : ContinuousOn (fun p : Par × ℝ × ℝ => F.B 0 p.1 p.2.2) (softDomain F K uc η δ0) :=
      hB0c.comp (continuousOn_fst.prodMk hu_dom)
        (fun p hp => ⟨hp.1, hp.2.2.1, hp.2.2.2.trans (huc_in p.1 hp.1).2.le⟩)
    have ha_dom : ContinuousOn (fun p : Par × ℝ × ℝ => softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2.1 p.2.2)
        (softDomain F K uc η δ0) := by
      unfold softPhysA
      refine (hX_dom.sub hB_dom).div (continuousOn_const.mul (((continuousOn_const.sub hu_dom).mul hG_dom).sqrt)) ?_
      intro p hp
      have hLG : 0 < (F.L - p.2.2) * F.G 0 p.1 p.2.2 :=
        mul_pos (by linarith [hp.2.2.2, (huc_in p.1 hp.1).2]) (hGpos p.1 hp.1 p.2.2 ⟨hp.2.2.1, hp.2.2.2.trans (huc_in p.1 hp.1).2.le⟩)
      exact (by positivity : 0 < 2 * Real.sqrt ((F.L - p.2.2) * F.G 0 p.1 p.2.2)).ne'
    refine (ha_dom.add ((ha_dom.pow 2).sub hu_dom).sqrt).log ?_
    intro p hp
    have h1 := (softPhysA_pos_and_sq_gt (lt_of_le_of_lt hp.2.2.2 (huc_in p.1 hp.1).2)
      (hGpos p.1 hp.1 p.2.2 ⟨hp.2.2.1, hp.2.2.2.trans (huc_in p.1 hp.1).2.le⟩)
      (hgeom p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).1
      (hgeom p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).2).1
    exact (by positivity : 0 < softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2.1 p.2.2 +
      Real.sqrt (softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2.1 p.2.2 ^ 2 - p.2.2)).ne'
  -- Uniform bound on `gInt` on `softDomain` (by compactness)
  obtain ⟨Mg, hMg⟩ : ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ p ∈ softDomain F K uc η δ0, |gInt p| ≤ Mg := by
    rcases (softDomain F K uc η δ0).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun p hp => by rw [hemp] at hp; exact hp.elim⟩
    · obtain ⟨M, hM⟩ := hDom.exists_bound_of_continuousOn hgInt_cont
      refine ⟨max M 0, le_max_right _ _, fun p hp => ?_⟩
      have h1 : |gInt p| ≤ M := by simpa [Real.norm_eq_abs] using hM p hp
      exact h1.trans (le_max_left _ _)
  -- Rewrite the integral `∫ s in u..u2, gInt(μ, X, s)` on `[0, 1]` by linear change of variables `s = u + t * (u2 - u)`
  have hAtilde_cont : ContinuousOn (fun p : Par × ℝ × ℝ =>
      softAtilde F.L (F.G 0 p.1) (F.B 0 p.1) Fstar (uc p.1 - η / 2) p.2.1 p.2.2) (softDomain F K uc η δ0) := by
    have huc_dom : ContinuousOn (fun p : Par × ℝ × ℝ => uc p.1 - η / 2) (softDomain F K uc η δ0) :=
      (huc_cont.comp (s := softDomain F K uc η δ0) continuous_fst.continuousOn (fun p hp => hp.1)).sub continuousOn_const
    have hu_dom : ContinuousOn (fun p : Par × ℝ × ℝ => p.2.2) (softDomain F K uc η δ0) :=
      (continuous_snd.comp continuous_snd).continuousOn
    have hlog_u2 : ContinuousOn (fun p : Par × ℝ × ℝ => (uc p.1 - η / 2) * Real.log (uc p.1 - η / 2)) (softDomain F K uc η δ0) :=
      huc_dom.mul (huc_dom.log (fun p hp => (huc_in p.1 hp.1).1.ne'))
    -- Continuity of the parametric integral `p ↦ (u2 - u) * ∫ t in (0:ℝ)..1, gInt(μ, X, u + t * (u2 - u))`
    have hint_cont : ContinuousOn (fun p : Par × ℝ × ℝ =>
        ∫ s in p.2.2..(uc p.1 - η / 2), gInt (p.1, p.2.1, s)) (softDomain F K uc η δ0) := by
      -- Express as `(u2 - u) * ∫ t in (0:ℝ)..1, gInt (μ, X, u + t * (u2 - u))`
      have hrew : EqOn (fun p : Par × ℝ × ℝ => ∫ s in p.2.2..(uc p.1 - η / 2), gInt (p.1, p.2.1, s))
          (fun p : Par × ℝ × ℝ => (uc p.1 - η / 2 - p.2.2) *
            ∫ t in (0 : ℝ)..1, gInt (p.1, p.2.1, p.2.2 + t * (uc p.1 - η / 2 - p.2.2)))
          (softDomain F K uc η δ0) := by
        rintro ⟨μ, X, u⟩ hp
        dsimp only
        set d := uc μ - η / 2 - u with hd_def
        rcases eq_or_ne d 0 with hd | hd
        · have heq : uc μ - η / 2 = u := by linarith only [hd, hd_def]
          rw [heq, integral_same, hd, zero_mul]
        · have h1 := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
            (fun y => gInt (μ, X, u + y)) hd
          simp only [zero_mul, one_mul, smul_eq_mul] at h1
          have h2 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := d)
            (fun s => gInt (μ, X, s)) u
          simp only [add_zero, show u + d = uc μ - η / 2 by linarith only [hd_def]] at h2
          rw [← h2, h1]
          field_simp
      refine ContinuousOn.congr ?_ hrew
      refine (huc_dom.sub hu_dom).mul ?_
      -- Continuity of `p ↦ ∫ t in (0:ℝ)..1, H(p, t)` on `softDomain` by `continuous_integral_Icc_of_continuous`
      rw [continuousOn_iff_continuous_domRestrict]
      let H : (softDomain F K uc η δ0) → ℝ → ℝ :=
        fun p t => gInt (p.1.1, p.1.2.1, p.1.2.2 + t * (uc p.1.1 - η / 2 - p.1.2.2))
      have hH_cont : Continuous (fun q : (softDomain F K uc η δ0) × Icc (0 : ℝ) 1 => H q.1 q.2.1) := by
        have hmap : Continuous (fun q : (softDomain F K uc η δ0) × Icc (0 : ℝ) 1 =>
            (q.1.1.1, q.1.1.2.1, q.1.1.2.2 + q.2.1 * (uc q.1.1.1 - η / 2 - q.1.1.2.2))) := by
          have h1 : Continuous (fun q : (softDomain F K uc η δ0) × Icc (0 : ℝ) 1 => q.1.1.1) :=
            continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
          have h2 : Continuous (fun q : (softDomain F K uc η δ0) × Icc (0 : ℝ) 1 => q.1.1.2.1) :=
            continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
          have h3 : Continuous (fun q : (softDomain F K uc η δ0) × Icc (0 : ℝ) 1 => q.1.1.2.2) :=
            continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
          have h4 : Continuous (fun q : (softDomain F K uc η δ0) × Icc (0 : ℝ) 1 => uc q.1.1.1 - η / 2) :=
            (huc_dom.domRestrict.comp continuous_fst)
          have h5 : Continuous (fun q : (softDomain F K uc η δ0) × Icc (0 : ℝ) 1 => (q.2 : ℝ)) :=
            continuous_subtype_val.comp continuous_snd
          exact h1.prodMk (h2.prodMk (h3.add (h5.mul (h4.sub h3))))
        have hmem : ∀ q : (softDomain F K uc η δ0) × Icc (0 : ℝ) 1,
            (q.1.1.1, q.1.1.2.1, q.1.1.2.2 + q.2.1 * (uc q.1.1.1 - η / 2 - q.1.1.2.2)) ∈ softDomain F K uc η δ0 := by
          rintro ⟨⟨⟨μ, X, u⟩, hμ, hX, hu0, hu2⟩, ⟨t, ht0, ht1⟩⟩
          refine ⟨hμ, hX, ?_, ?_⟩
          · nlinarith only [hu0, hu2, ht0]
          · nlinarith only [hu0, hu2, ht1]
        exact hgInt_cont.comp_continuous hmap hmem
      exact continuous_integral_Icc_of_continuous (zero_le_one : (0 : ℝ) ≤ 1) hH_cont
    unfold softAtilde
    exact (((continuousOn_const.sub (continuousOn_const.mul (hlog_u2.sub huc_dom))).sub
      (continuousOn_const.mul hu_dom)).add hint_cont)
  -- `softA` is continuous on `softDomain` (since `u ↦ u * log u` is continuous on `ℝ`)
  have hA_cont : ContinuousOn (fun p : Par × ℝ × ℝ =>
      softA F.L (F.G 0 p.1) (F.B 0 p.1) Fstar (uc p.1 - η / 2) p.2.1 p.2.2) (softDomain F K uc η δ0) := by
    unfold softA
    have hu_dom : ContinuousOn (fun p : Par × ℝ × ℝ => p.2.2) (softDomain F K uc η δ0) :=
      (continuous_snd.comp continuous_snd).continuousOn
    have hmul : ContinuousOn (fun p : Par × ℝ × ℝ => (1 / 2 : ℝ) * (p.2.2 * Real.log p.2.2)) (softDomain F K uc η δ0) :=
      continuousOn_const.mul (Real.continuous_mul_log.comp_continuousOn hu_dom)
    refine hAtilde_cont.add (hmul.congr fun p _ => by ring)
  -- Uniform upper bound `MA` on `softA`, hence uniform upper bound `CY` on `Y`
  obtain ⟨MA, hMA⟩ : ∃ MA : ℝ, 0 ≤ MA ∧ ∀ p ∈ softDomain F K uc η δ0,
      softA F.L (F.G 0 p.1) (F.B 0 p.1) Fstar (uc p.1 - η / 2) p.2.1 p.2.2 ≤ MA := by
    rcases (softDomain F K uc η δ0).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun p hp => by rw [hemp] at hp; exact hp.elim⟩
    · obtain ⟨M, hM⟩ := hDom.exists_bound_of_continuousOn hA_cont
      refine ⟨max M 0, le_max_right _ _, fun p hp => ?_⟩
      have h1 : |softA F.L (F.G 0 p.1) (F.B 0 p.1) Fstar (uc p.1 - η / 2) p.2.1 p.2.2| ≤ M := by
        simpa [Real.norm_eq_abs] using hM p hp
      exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
  set CY := 2 * Real.sqrt F.L + 2 * Real.sqrt MA
  have hCY_nn : 0 ≤ CY := by positivity
  have hY_le : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2), Y μ X u ≤ CY := by
    intro μ hμ X hX u hu
    have hA_ge := hAge (μ, X, u) ⟨hμ, hX, hu⟩
    have hA_pos : 0 < softA F.L (F.G 0 μ) (F.B 0 μ) Fstar (uc μ - η / 2) X u := lt_of_lt_of_le hFstar hA_ge
    obtain ⟨hYgt, hYF⟩ := softWeberY_spec F uc η Fstar hu.1 hA_pos
    have hsq := Fmod_ge_sq hu.1 hYgt.le
    have hA_le := hMA.2 (μ, X, u) ⟨hμ, hX, hu⟩
    have huL : u ≤ F.L := hu.2.trans (huc_in μ hμ).2.le
    have hsu : Real.sqrt u ≤ Real.sqrt F.L := Real.sqrt_le_sqrt huL
    have hsqMA : Real.sqrt MA ^ 2 = MA := Real.sq_sqrt hMA.1
    have hdiff : Y μ X u - 2 * Real.sqrt u ≤ 2 * Real.sqrt MA := by
      nlinarith only [hsq, hYF, hA_le, hsqMA, Real.sqrt_nonneg MA, hYgt]
    linarith only [hdiff, hsu]
  -- Joint continuity of `Y` on `softDomain` via `isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt`
  have hY_cont : ContinuousOn (fun p : Par × ℝ × ℝ => Y p.1 p.2.1 p.2.2) (softDomain F K uc η δ0) := by
    intro p0 hp0
    show Tendsto (fun p : Par × ℝ × ℝ => Y p.1 p.2.1 p.2.2) (𝓝[softDomain F K uc η δ0] p0) (𝓝 (Y p0.1 p0.2.1 p0.2.2))
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (s := Icc 0 CY) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact ⟨(hY_forb p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).2.le, hY_le p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2⟩
    intro z hz hclu
    -- Show `4 * p0.2.2 + cF ≤ z^2` and `Ftilde p0.2.2 z = softAtilde p0`
    have hcl_pair : MapClusterPt (p0, z) (𝓝[softDomain F K uc η δ0] p0) (fun p => (p, Y p.1 p.2.1 p.2.2)) := by
      -- Since `p ↦ p` tends to `p0` and `z` is a cluster point of `Y p`, `(p0, z)` is a cluster point of `(p, Y p)`
      rw [mapClusterPt_iff_frequently] at hclu ⊢
      intro U hU
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
      obtain ⟨U1, hU1, U2, hU2, hsubU⟩ := hU
      have h1 : ∀ᶠ p in 𝓝[softDomain F K uc η δ0] p0, p ∈ U1 := nhdsWithin_le_nhds hU1
      have h2 := hclu U2 hU2
      exact (h2.and_eventually h1).mono fun p ⟨hp2, hp1⟩ => hsubU ⟨hp1, hp2⟩
    -- `z^2 - 4 * p0.2.2 ≥ cF` (closed condition)
    have hz_forb : 4 * p0.2.2 + cF ≤ z ^ 2 := by
      by_contra hlt
      push Not at hlt
      have hcont_g : ContinuousAt (fun q : (Par × ℝ × ℝ) × ℝ => 4 * q.1.2.2 + cF - q.2 ^ 2) (p0, z) := by fun_prop
      have hev : ∀ᶠ q in 𝓝 (p0, z), 0 < 4 * q.1.2.2 + cF - q.2 ^ 2 :=
        Filter.Tendsto.eventually_const_lt (by linarith) hcont_g
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := hev
      have hfreq := (mapClusterPt_iff_frequently.1 hclu) _ hpb
      have hdom_ev : ∀ᶠ p in 𝓝[softDomain F K uc η δ0] p0, pa p ∧ p ∈ softDomain F K uc η δ0 :=
        Filter.Eventually.and (nhdsWithin_le_nhds hpa) self_mem_nhdsWithin
      obtain ⟨p, hp_b, hp_a, hp_dom⟩ := (hfreq.and_eventually hdom_ev).exists
      have hgt := hab hp_a hp_b
      have hforb := (hY_forb p.1 hp_dom.1 p.2.1 hp_dom.2.1 p.2.2 hp_dom.2.2).1
      linarith
    have hz_pos : 0 < z := by
      have hsq : 0 < z ^ 2 := by linarith [hp0.2.2.1]
      nlinarith only [hz.1, hsq]
    have hz_gt : 2 * Real.sqrt p0.2.2 < z := by
      have hsq : (2 * Real.sqrt p0.2.2) ^ 2 = 4 * p0.2.2 := by rw [mul_pow, Real.sq_sqrt hp0.2.2.1]; ring
      nlinarith only [hz_forb, hcF_pos, hsq, hz_pos, Real.sqrt_nonneg p0.2.2]
    -- `Ftilde p0.2.2 z = softAtilde p0`
    have hFtilde_cont : ContinuousAt (fun q : (Par × ℝ × ℝ) × ℝ => Ftilde q.1.2.2 q.2) (p0, z) := by
      unfold Ftilde
      have hsq : ContinuousAt (fun q : (Par × ℝ × ℝ) × ℝ => Real.sqrt (q.2 ^ 2 - 4 * q.1.2.2)) (p0, z) := by fun_prop
      have hlog : ContinuousAt (fun q : (Par × ℝ × ℝ) × ℝ => Real.log (q.2 + Real.sqrt (q.2 ^ 2 - 4 * q.1.2.2))) (p0, z) :=
        (continuousAt_snd.add hsq).log (by positivity : 0 < z + Real.sqrt (z ^ 2 - 4 * p0.2.2)).ne'
      fun_prop
    have hdiff_cont : ContinuousWithinAt
        (fun q : (Par × ℝ × ℝ) × ℝ => |Ftilde q.1.2.2 q.2 -
          softAtilde F.L (F.G 0 q.1.1) (F.B 0 q.1.1) Fstar (uc q.1.1 - η / 2) q.1.2.1 q.1.2.2|)
        (softDomain F K uc η δ0 ×ˢ univ) (p0, z) := by
      refine (hFtilde_cont.continuousWithinAt.sub ?_).abs
      exact (hAtilde_cont.comp (s := softDomain F K uc η δ0 ×ˢ univ) continuous_fst.continuousOn (fun q hq => hq.1)).continuousWithinAt ⟨hp0, trivial⟩
    have hdiff_zero : Ftilde p0.2.2 z - softAtilde F.L (F.G 0 p0.1) (F.B 0 p0.1) Fstar (uc p0.1 - η / 2) p0.2.1 p0.2.2 = 0 := by
      by_contra hne
      have hpos : 0 < |Ftilde p0.2.2 z - softAtilde F.L (F.G 0 p0.1) (F.B 0 p0.1) Fstar (uc p0.1 - η / 2) p0.2.1 p0.2.2| :=
        abs_pos.mpr hne
      have hev : ∀ᶠ q in 𝓝[softDomain F K uc η δ0 ×ˢ univ] (p0, z),
          0 < |Ftilde q.1.2.2 q.2 - softAtilde F.L (F.G 0 q.1.1) (F.B 0 q.1.1) Fstar (uc q.1.1 - η / 2) q.1.2.1 q.1.2.2| :=
        Filter.Tendsto.eventually_const_lt hpos hdiff_cont
      rw [nhdsWithin_prod_eq, Filter.eventually_prod_iff] at hev
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := hev
      rw [nhdsWithin_univ] at hpb
      have hfreq := (mapClusterPt_iff_frequently.1 hclu) _ hpb
      have hdom_ev : ∀ᶠ p in 𝓝[softDomain F K uc η δ0] p0, pa p ∧ p ∈ softDomain F K uc η δ0 :=
        hpa.and self_mem_nhdsWithin
      obtain ⟨p, hp_b, hp_a, hp_dom⟩ := (hfreq.and_eventually hdom_ev).exists
      have hgt := hab hp_a hp_b
      have hA_pos : 0 < softA F.L (F.G 0 p.1) (F.B 0 p.1) Fstar (uc p.1 - η / 2) p.2.1 p.2.2 :=
        lt_of_lt_of_le hFstar (hAge p hp_dom)
      have hF := (softWeberY_spec F uc η Fstar hp_dom.2.2.1 hA_pos).2
      unfold Fmod softA at hF
      have hzero : Ftilde p.2.2 (Y p.1 p.2.1 p.2.2) -
          softAtilde F.L (F.G 0 p.1) (F.B 0 p.1) Fstar (uc p.1 - η / 2) p.2.1 p.2.2 = 0 := by linarith
      rw [hzero, abs_zero] at hgt
      exact lt_irrefl 0 hgt
    have hFmod_eq : Fmod p0.2.2 z = softA F.L (F.G 0 p0.1) (F.B 0 p0.1) Fstar (uc p0.1 - η / 2) p0.2.1 p0.2.2 := by
      unfold Fmod softA; linarith
    have hA0_pos : 0 < softA F.L (F.G 0 p0.1) (F.B 0 p0.1) Fstar (uc p0.1 - η / 2) p0.2.1 p0.2.2 :=
      lt_of_lt_of_le hFstar (hAge p0 hp0)
    have hY0 := softWeberY_spec F uc η Fstar hp0.2.2.1 hA0_pos
    exact (Fmod_strictMonoOn hp0.2.2.1).injOn hz_gt.le hY0.1.le (hFmod_eq.trans hY0.2.symm)
  -- Step 3: Explicit ODE `Y'(u) = Φ(u, Y(u))` and `C^3` regularity + uniform derivative bounds
  -- For fixed `μ ∈ K`, `|X - bandHi μ| ≤ δ0`, `u ∈ [0, u2]`:
  -- `Y'(u) = 2 * log((Y(u) + √(Y(u)^2 - 4 u)) / (2 * (a(u) + √(a(u)^2 - u)))) / √(Y(u)^2 - 4 u)`
  set Φ : Par → ℝ → ℝ × ℝ → ℝ := fun μ X q =>
    2 * Real.log ((q.2 + Real.sqrt (q.2 ^ 2 - 4 * q.1)) /
      (2 * (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X q.1 +
        Real.sqrt (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X q.1 ^ 2 - q.1)))) /
    Real.sqrt (q.2 ^ 2 - 4 * q.1)
  have hY_ode : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ u ∈ Icc 0 (uc μ - η / 2),
      HasDerivWithinAt (Y μ X) (Φ μ X (u, Y μ X u)) (Icc 0 (uc μ - η / 2)) u := by
    intro μ hμ X hX u hu
    set u2 := uc μ - η / 2
    have hu2in := huc_in μ hμ
    have hYforb := hY_forb μ hμ X hX u hu
    have h4lt : 4 * u < Y μ X u ^ 2 := by linarith
    -- Fréchet derivative of `Ftilde` at `(u, Y μ X u)`
    have hF_diff : HasFDerivAt (fun q : ℝ × ℝ => Ftilde q.1 q.2)
        ((-(1 / 2) - Real.log ((Y μ X u + Real.sqrt (Y μ X u ^ 2 - 4 * u)) / 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         ((1 / 2) * Real.sqrt (Y μ X u ^ 2 - 4 * u)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, Y μ X u) := by
      -- Prove via `ContDiffAt` or direct composition; here `Ftilde` is `C^∞` on `{0 < z ∧ 4u < z^2}`
      have hF_u := hasDerivAt_Ftilde_u hYforb.2 h4lt
      have hF_z := hasDerivAt_Ftilde_z hYforb.2 h4lt
      have hcd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Ftilde q.1 q.2) (u, Y μ X u) := by
        unfold Ftilde
        have h1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => q.2 ^ 2 - 4 * q.1) (u, Y μ X u) := by fun_prop
        have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Real.sqrt (q.2 ^ 2 - 4 * q.1)) (u, Y μ X u) :=
          h1.sqrt (by linarith)
        have h3 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Real.log (q.2 + Real.sqrt (q.2 ^ 2 - 4 * q.1))) (u, Y μ X u) :=
          (contDiffAt_snd.add h2).log (by have := hYforb.2; positivity : 0 < Y μ X u + Real.sqrt (Y μ X u ^ 2 - 4 * u)).ne'
        fun_prop
      have hfd := hcd.differentiableAt one_ne_zero |>.hasFDerivAt
      have h1 : fderiv ℝ (fun q : ℝ × ℝ => Ftilde q.1 q.2) (u, Y μ X u) (1, 0) =
          -(1 / 2) - Real.log ((Y μ X u + Real.sqrt (Y μ X u ^ 2 - 4 * u)) / 2) := by
        have hc := hfd.comp u ((hasDerivAt_id u).prodMk (hasDerivAt_const u (Y μ X u))).hasFDerivAt
        simpa using hc.hasDerivAt.unique hF_u
      have h2 : fderiv ℝ (fun q : ℝ × ℝ => Ftilde q.1 q.2) (u, Y μ X u) (0, 1) =
          (1 / 2) * Real.sqrt (Y μ X u ^ 2 - 4 * u) := by
        have hc := hfd.comp (Y μ X u) ((hasDerivAt_const (Y μ X u) u).prodMk (hasDerivAt_id (Y μ X u))).hasFDerivAt
        simpa using hc.hasDerivAt.unique hF_z
      convert hfd using 1
      apply ContinuousLinearMap.ext
      rintro ⟨x, y⟩
      have hsplit : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hsplit, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, h2]
      simp [smul_eq_mul]
    -- Derivative of `softAtilde` within `[0, u2]` at `u`
    have hA_deriv : HasDerivWithinAt (softAtilde F.L (F.G 0 μ) (F.B 0 μ) Fstar u2 X)
        (-(1 / 2) - gInt (μ, X, u)) (Icc 0 u2) u := by
      have hg_cont : ContinuousOn (fun s => gInt (μ, X, s)) (Icc 0 u2) :=
        hgInt_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
          (fun s hs => ⟨hμ, hX, hs⟩)
      have hint_d : HasDerivWithinAt (fun v => ∫ s in v..u2, gInt (μ, X, s)) (-gInt (μ, X, u)) (Icc 0 u2) u := by
        have hrew : (fun v => ∫ s in v..u2, gInt (μ, X, s)) = fun v => -(∫ s in u2..v, gInt (μ, X, s)) := by
          funext v; exact intervalIntegral.integral_symm u2 v
        rw [hrew]
        suffices h : HasDerivWithinAt (fun v => ∫ s in u2..v, gInt (μ, X, s)) (gInt (μ, X, u)) (Icc 0 u2) u from h.neg
        rw [hasDerivWithinAt_iff_tendsto_slope]
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hc := Metric.continuousWithinAt_iff.mp (hg_cont.continuousWithinAt hu) ε hε
        obtain ⟨δ, hδ, hball⟩ := hc
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds u hδ), self_mem_nhdsWithin] with v hv hvs
        have hvne : v - u ≠ 0 := sub_ne_zero.mpr hvs.2
        have hint_uv : IntervalIntegrable (fun s => gInt (μ, X, s)) volume u v :=
          (hg_cont.mono (uIcc_subset_Icc hu hvs.1)).intervalIntegrable
        have hsub_u : (∫ s in u2..v, gInt (μ, X, s)) - (∫ s in u2..u, gInt (μ, X, s)) = ∫ s in u..v, gInt (μ, X, s) := by
          have h1 := intervalIntegral.integral_add_adjacent_intervals (a := u2) (b := u) (c := v)
            ((hg_cont.mono (Icc_subset_Icc hu.1 le_rfl)).intervalIntegrable_of_Icc hu.2).symm hint_uv
          linarith
        rw [slope_def_field, Real.dist_eq, hsub_u]
        have hconst : gInt (μ, X, u) = (∫ _ in u..v, gInt (μ, X, u)) / (v - u) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp
        have hint_sub : (∫ s in u..v, gInt (μ, X, s)) - (∫ _ in u..v, gInt (μ, X, u)) =
            ∫ s in u..v, (gInt (μ, X, s) - gInt (μ, X, u)) :=
          (intervalIntegral.integral_sub hint_uv intervalIntegrable_const).symm
        rw [hconst, ← sub_div, hint_sub, abs_div, div_lt_iff₀ (abs_pos.mpr hvne)]
        have hlt_bound : ∃ M < ε, ∀ s ∈ uIcc u v, |gInt (μ, X, s) - gInt (μ, X, u)| ≤ M := by
          have hc_sub : ContinuousOn (fun s => |gInt (μ, X, s) - gInt (μ, X, u)|) (uIcc u v) :=
            ((hg_cont.mono (uIcc_subset_Icc hu hvs.1)).sub continuousOn_const).abs
          obtain ⟨s0, hs0, hmax⟩ := isCompact_uIcc.exists_isMaxOn (nonempty_uIcc) hc_sub
          refine ⟨|gInt (μ, X, s0) - gInt (μ, X, u)|, ?_, fun s hs => hmax hs⟩
          have hs0_mem : s0 ∈ Icc 0 u2 := uIcc_subset_Icc hu hvs.1 hs0
          have hs0_dist : dist s0 u < δ := by
            rw [Metric.mem_ball, Real.dist_eq] at hv
            rw [Real.dist_eq]
            rcases le_total u v with huv | hvu
            · rw [uIcc_of_le huv] at hs0
              have : |s0 - u| ≤ |v - u| := by rw [abs_of_nonneg (by linarith [hs0.1]), abs_of_nonneg (by linarith)]; linarith [hs0.2]
              linarith
            · rw [uIcc_of_ge hvu] at hs0
              have : |s0 - u| ≤ |v - u| := by rw [abs_of_nonpos (by linarith [hs0.2]), abs_of_nonpos (by linarith)]; linarith [hs0.1]
              linarith
          simpa [Real.dist_eq] using hball hs0_mem hs0_dist
        obtain ⟨M, hMlt, hM⟩ := hlt_bound
        calc |∫ s in u..v, (gInt (μ, X, s) - gInt (μ, X, u))|
            ≤ M * |v - u| := by
              have := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => gInt (μ, X, s) - gInt (μ, X, u)) (C := M)
                (fun s hs => by simpa [Real.norm_eq_abs] using hM s (uIoc_subset_uIcc hs))
              simpa [Real.norm_eq_abs] using this
          _ < ε * |v - u| := mul_lt_mul_of_pos_right hMlt (abs_pos.mpr hvne)
      unfold softAtilde
      have hlin : HasDerivWithinAt (fun v : ℝ => Fstar - (1 / 2) * (u2 * Real.log u2 - u2) - (1 / 2) * v)
          (-(1 / 2)) (Icc 0 u2) u := by
        have h1 := (hasDerivWithinAt_const u (Icc 0 u2) (Fstar - (1 / 2) * (u2 * Real.log u2 - u2))).sub
          ((hasDerivWithinAt_id u (Icc 0 u2)).const_mul (1 / 2 : ℝ))
        refine h1.congr_deriv ?_; ring
      exact hlin.add hint_d
    have hF2ne : (1 / 2) * Real.sqrt (Y μ X u ^ 2 - 4 * u) ≠ 0 := by
      have : 0 < Real.sqrt (Y μ X u ^ 2 - 4 * u) := Real.sqrt_pos.mpr (by linarith)
      positivity
    have heq : ∀ v ∈ Icc 0 u2, Ftilde v (Y μ X v) = softAtilde F.L (F.G 0 μ) (F.B 0 μ) Fstar u2 X v := by
      intro v hv
      have hA_pos : 0 < softA F.L (F.G 0 μ) (F.B 0 μ) Fstar u2 X v :=
        lt_of_lt_of_le hFstar (hAge (μ, X, v) ⟨hμ, hX, hv⟩)
      have hF := (softWeberY_spec F uc η Fstar hv.1 hA_pos).2
      unfold Fmod softA at hF
      linarith
    have hyc : ContinuousWithinAt (Y μ X) (Icc 0 u2) u :=
      (hY_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        (fun v hv => ⟨hμ, hX, hv⟩)).continuousWithinAt hu
    have hd := hasDerivWithinAt_of_implicit hu heq hyc hF_diff hF2ne hA_deriv
    refine hd.congr_deriv ?_
    simp only [Φ, gInt]
    have hpos1 : 0 < Y μ X u + Real.sqrt (Y μ X u ^ 2 - 4 * u) := by
      have := hYforb.2; positivity
    have hpos2 : 0 < softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u +
        Real.sqrt (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u ^ 2 - u) := by
      have h1 := (softPhysA_pos_and_sq_gt (lt_of_le_of_lt hu.2 hu2in.2)
        (hGpos μ hμ u ⟨hu.1, hu.2.trans hu2in.2.le⟩) (hgeom μ hμ X hX u hu).1 (hgeom μ hμ X hX u hu).2).1
      positivity
    rw [Real.log_div hpos1.ne' (mul_pos two_pos hpos2).ne', Real.log_div hpos1.ne' (by norm_num),
      Real.log_mul (by norm_num) hpos2.ne']
    ring
  -- `C^3` regularity in `u` and uniform bounds on `iteratedDerivWithin i` for `i ≤ 3`
  -- Wait: for `contDiffOn_three_of_ode`, `Φ μ X` is `C^2` on `Icc 0 u2 × Ioi ...`
  -- Rather than requiring an open set `U` (since `G0, B0` are only `ContDiffOn` on `Icc 0 L`),
  -- we use `contDiffOn_succ_iff_derivWithin` directly on `Icc 0 u2`!
  have hY_cd3 : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ContDiffOn ℝ 3 (Y μ X) (Icc 0 (uc μ - η / 2)) := by
    intro μ hμ X hX
    set u2 := uc μ - η / 2 with hu2_def
    have hu2in := huc_in μ hμ
    have hud : UniqueDiffOn ℝ (Icc 0 u2) := uniqueDiffOn_Icc hu2in.1
    have hsubL : Icc 0 u2 ⊆ Icc 0 F.L := Icc_subset_Icc le_rfl hu2in.2.le
    have hG3 : ContDiffOn ℝ 3 (F.G 0 μ) (Icc 0 u2) := (hR.1.1 μ hμ).mono hsubL
    have hB3 : ContDiffOn ℝ 3 (F.B 0 μ) (Icc 0 u2) := (hR.2.1 μ hμ).mono hsubL
    -- `softPhysA` and `gInt` are `C^3` on `Icc 0 u2`
    have ha3 : ContDiffOn ℝ 3 (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X) (Icc 0 u2) := by
      unfold softPhysA
      have hLG : ContDiffOn ℝ 3 (fun u => Real.sqrt ((F.L - u) * F.G 0 μ u)) (Icc 0 u2) := by
        refine ((contDiffOn_const.sub contDiffOn_id).mul hG3).sqrt ?_
        intro u hu
        show (F.L - u) * F.G 0 μ u ≠ 0
        exact (mul_pos (by linarith [hu.2, hu2in.2, hu2_def]) (hGpos μ hμ u (hsubL hu))).ne'
      refine (contDiffOn_const.sub hB3).div (contDiffOn_const.mul hLG) ?_
      intro u hu
      have hpos : 0 < (F.L - u) * F.G 0 μ u := mul_pos (by linarith [hu.2, hu2in.2, hu2_def]) (hGpos μ hμ u (hsubL hu))
      exact (by positivity : 0 < 2 * Real.sqrt ((F.L - u) * F.G 0 μ u)).ne'
    have hg3 : ContDiffOn ℝ 3 (fun u => gInt (μ, X, u)) (Icc 0 u2) := by
      have hsq : ContDiffOn ℝ 3 (fun u => Real.sqrt (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u ^ 2 - u)) (Icc 0 u2) := by
        refine ((ha3.pow 2).sub contDiffOn_id).sqrt ?_
        intro u hu
        exact (sub_pos.mpr (softPhysA_pos_and_sq_gt (lt_of_le_of_lt hu.2 hu2in.2)
          (hGpos μ hμ u (hsubL hu)) (hgeom μ hμ X hX u hu).1 (hgeom μ hμ X hX u hu).2).2).ne'
      refine (ha3.add hsq).log ?_
      intro u hu
      have h1 := (softPhysA_pos_and_sq_gt (lt_of_le_of_lt hu.2 hu2in.2)
        (hGpos μ hμ u (hsubL hu)) (hgeom μ hμ X hX u hu).1 (hgeom μ hμ X hX u hu).2).1
      exact (by positivity : 0 < softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u +
        Real.sqrt (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u ^ 2 - u)).ne'
    -- Helper: if `Y μ X` is `C^k` on `Icc 0 u2` (`k ≤ 2`), then `u ↦ Φ μ X (u, Y μ X u)` is `C^k` on `Icc 0 u2`
    have hstep : ∀ k : ℕ, k ≤ 2 → ContDiffOn ℝ (k : WithTop ℕ∞) (Y μ X) (Icc 0 u2) →
        ContDiffOn ℝ (k : WithTop ℕ∞) (fun u => Φ μ X (u, Y μ X u)) (Icc 0 u2) := by
      intro k hk hyk
      have hsqY : ContDiffOn ℝ (k : WithTop ℕ∞) (fun u => Real.sqrt (Y μ X u ^ 2 - 4 * u)) (Icc 0 u2) := by
        refine ((hyk.pow 2).sub (contDiffOn_const.mul contDiffOn_id)).sqrt ?_
        intro u hu
        have := (hY_forb μ hμ X hX u hu).1
        show Y μ X u ^ 2 - 4 * u ≠ 0
        linarith only [this, hcF_pos]
      have hlogY : ContDiffOn ℝ (k : WithTop ℕ∞) (fun u => Real.log (Y μ X u + Real.sqrt (Y μ X u ^ 2 - 4 * u))) (Icc 0 u2) := by
        refine (hyk.add hsqY).log ?_
        intro u hu
        have := (hY_forb μ hμ X hX u hu).2
        exact (by positivity : 0 < Y μ X u + Real.sqrt (Y μ X u ^ 2 - 4 * u)).ne'
      have hgk : ContDiffOn ℝ (k : WithTop ℕ∞) (fun u => gInt (μ, X, u)) (Icc 0 u2) :=
        hg3.of_le (by exact_mod_cast (by omega : k ≤ 3))
      have hrew : EqOn (fun u => Φ μ X (u, Y μ X u))
          (fun u => 2 * (Real.log (Y μ X u + Real.sqrt (Y μ X u ^ 2 - 4 * u)) - Real.log 2 - gInt (μ, X, u)) /
            Real.sqrt (Y μ X u ^ 2 - 4 * u)) (Icc 0 u2) := by
        intro u hu
        simp only [Φ, gInt]
        have hpos1 : 0 < Y μ X u + Real.sqrt (Y μ X u ^ 2 - 4 * u) := by
          have := (hY_forb μ hμ X hX u hu).2; positivity
        have hpos2 : 0 < softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u +
            Real.sqrt (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u ^ 2 - u) := by
          have h1 := (softPhysA_pos_and_sq_gt (lt_of_le_of_lt hu.2 hu2in.2)
            (hGpos μ hμ u (hsubL hu)) (hgeom μ hμ X hX u hu).1 (hgeom μ hμ X hX u hu).2).1
          positivity
        rw [Real.log_div hpos1.ne' (by positivity), Real.log_mul (by norm_num) hpos2.ne']
        ring
      refine ContDiffOn.congr (f := fun u => 2 * (Real.log (Y μ X u + Real.sqrt (Y μ X u ^ 2 - 4 * u)) - Real.log 2 - gInt (μ, X, u)) /
            Real.sqrt (Y μ X u ^ 2 - 4 * u)) ?_ hrew
      refine ((contDiffOn_const.mul ((hlogY.sub contDiffOn_const).sub hgk)).div hsqY) ?_
      intro u hu
      have h4 : 0 < Y μ X u ^ 2 - 4 * u := by linarith [(hY_forb μ hμ X hX u hu).1]
      exact (Real.sqrt_pos.mpr h4).ne'
    have hdiff : DifferentiableOn ℝ (Y μ X) (Icc 0 u2) := fun u hu => (hY_ode μ hμ X hX u hu).differentiableWithinAt
    have hdeq : EqOn (derivWithin (Y μ X) (Icc 0 u2)) (fun u => Φ μ X (u, Y μ X u)) (Icc 0 u2) :=
      fun u hu => (hY_ode μ hμ X hX u hu).derivWithin (hud u hu)
    have hy0 : ContDiffOn ℝ (0 : WithTop ℕ∞) (Y μ X) (Icc 0 u2) :=
      contDiffOn_zero.mpr (hY_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        (fun u hu => ⟨hμ, hX, hu⟩))
    have hy1 : ContDiffOn ℝ (1 : WithTop ℕ∞) (Y μ X) (Icc 0 u2) := by
      rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
      exact ⟨hdiff, by simp, (hstep 0 (by omega) hy0).congr hdeq⟩
    have hy2 : ContDiffOn ℝ (2 : WithTop ℕ∞) (Y μ X) (Icc 0 u2) := by
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
      exact ⟨hdiff, by simp, (hstep 1 (by omega) hy1).congr hdeq⟩
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
    exact ⟨hdiff, by simp, (hstep 2 (by omega) hy2).congr hdeq⟩
  -- Step 4: Joint continuity of `iteratedDerivWithin i (Y μ X) (Icc 0 (uc μ - η / 2)) u` for `i ≤ 3`
  -- on `softDomain`, giving a uniform bound `C3` by compactness of `softDomain`.
  -- Helper: on `Icc 0 u2 ⊆ Icc 0 L` with `0 < u2`, `derivWithin f (Icc 0 u2) = derivWithin f (Icc 0 L)`
  -- for any `f` differentiable on `Icc 0 L` (by `HasDerivWithinAt.mono` and `UniqueDiffOn`).
  have hiter_sub : ∀ (f : ℝ → ℝ) (u2 : ℝ) (hu2pos : 0 < u2) (hu2L : u2 ≤ F.L) (k : ℕ),
      ContDiffOn ℝ (k : WithTop ℕ∞) f (Icc 0 F.L) →
      ∀ i ≤ k, ∀ u ∈ Icc 0 u2,
        iteratedDerivWithin i f (Icc 0 u2) u = iteratedDerivWithin i f (Icc 0 F.L) u := by
    intro f u2 hu2pos hu2L k hf i hi
    induction i with
    | zero => intro u _; simp [iteratedDerivWithin_zero]
    | succ j ih =>
      intro u hu
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
      have hsub : Icc 0 u2 ⊆ Icc 0 F.L := Icc_subset_Icc le_rfl hu2L
      have hcdj : ContDiffOn ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f (Icc 0 F.L) :=
        hf.of_le (by exact_mod_cast hi)
      have hdiff_j : DifferentiableOn ℝ (iteratedDerivWithin j f (Icc 0 F.L)) (Icc 0 F.L) :=
        hcdj.differentiableOn_iteratedDerivWithin (by exact_mod_cast (Nat.lt_succ_self j)) (uniqueDiffOn_Icc F.L_pos)
      have hd1 : HasDerivWithinAt (iteratedDerivWithin j f (Icc 0 F.L))
          (derivWithin (iteratedDerivWithin j f (Icc 0 F.L)) (Icc 0 F.L) u) (Icc 0 u2) u :=
        (hdiff_j u (hsub hu)).hasDerivWithinAt.mono hsub
      have hd2 : HasDerivWithinAt (iteratedDerivWithin j f (Icc 0 u2))
          (derivWithin (iteratedDerivWithin j f (Icc 0 F.L)) (Icc 0 F.L) u) (Icc 0 u2) u :=
        hd1.congr (fun v hv => ih (by omega) v hv) (ih (by omega) u hu)
      exact hd2.derivWithin (uniqueDiffOn_Icc hu2pos u hu)
  -- Continuous derivatives of `G0, B0` up to order 2 on `softDomain`
  have hGd_cont : ∀ i ≤ 2, ContinuousOn (fun p : Par × ℝ × ℝ =>
      iteratedDerivWithin i (F.G 0 p.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0) := by
    intro i hi
    have h0 : ContinuousOn (fun p : Par × ℝ × ℝ =>
        iteratedDerivWithin i (F.G 0 p.1) (Icc 0 F.L) p.2.2) (softDomain F K uc η δ0) :=
      (hR.1.2 i (by omega)).comp
        (continuousOn_fst.prodMk (continuous_snd.comp continuous_snd).continuousOn)
        (fun p hp => ⟨hp.1, hp.2.2.1, hp.2.2.2.trans (huc_in p.1 hp.1).2.le⟩)
    exact h0.congr fun p hp => hiter_sub (F.G 0 p.1) (uc p.1 - η / 2) (huc_in p.1 hp.1).1
      (huc_in p.1 hp.1).2.le 3 (hR.1.1 p.1 hp.1) i (by omega) p.2.2 hp.2.2
  have hBd_cont : ∀ i ≤ 2, ContinuousOn (fun p : Par × ℝ × ℝ =>
      iteratedDerivWithin i (F.B 0 p.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0) := by
    intro i hi
    have h0 : ContinuousOn (fun p : Par × ℝ × ℝ =>
        iteratedDerivWithin i (F.B 0 p.1) (Icc 0 F.L) p.2.2) (softDomain F K uc η δ0) :=
      (hR.2.2 i (by omega)).comp
        (continuousOn_fst.prodMk (continuous_snd.comp continuous_snd).continuousOn)
        (fun p hp => ⟨hp.1, hp.2.2.1, hp.2.2.2.trans (huc_in p.1 hp.1).2.le⟩)
    exact h0.congr fun p hp => hiter_sub (F.B 0 p.1) (uc p.1 - η / 2) (huc_in p.1 hp.1).1
      (huc_in p.1 hp.1).2.le 3 (hR.2.1 p.1 hp.1) i (by omega) p.2.2 hp.2.2
  -- Helper: given a family `f : Par → ℝ → ℝ → ℝ` with `C^2` slices on `Icc 0 u2` whose `0, 1, 2`
  -- derivatives are continuous on `softDomain`, algebraic operations (`+, -, *, /, sqrt, log`) preserve this.
  let HasContD2 (f : Par → ℝ → ℝ → ℝ) : Prop :=
    (∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ0 → ContDiffOn ℝ 2 (f μ X) (Icc 0 (uc μ - η / 2))) ∧
    ∀ i ≤ 2, ContinuousOn (fun p : Par × ℝ × ℝ =>
      iteratedDerivWithin i (f p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0)
  have hD2_const : ∀ c : ℝ, HasContD2 (fun _ _ _ => c) := by
    intro c
    refine ⟨fun _ _ _ _ => contDiffOn_const, fun i hi => ?_⟩
    rcases i with _ | j
    · simpa [iteratedDerivWithin_zero] using continuousOn_const
    · have h0 : EqOn (fun p : Par × ℝ × ℝ => iteratedDerivWithin (j + 1) (fun _ => c) (Icc 0 (uc p.1 - η / 2)) p.2.2)
          (fun _ => 0) (softDomain F K uc η δ0) := by
        intro p hp
        dsimp only
        rw [iteratedDerivWithin_succ']
        have : derivWithin (fun _ : ℝ => c) (Icc 0 (uc p.1 - η / 2)) = fun _ => 0 := by
          ext v; rw [show (fun _ : ℝ => c) = Function.const ℝ c from rfl, derivWithin_const]; rfl
        rw [this]
        exact iteratedDerivWithin_const_zero
      exact continuousOn_const.congr h0
  have hD2_u : HasContD2 (fun _ _ u => u) := by
    refine ⟨fun _ _ _ _ => contDiffOn_id, fun i hi => ?_⟩
    match i with
    | 0 =>
      have hc : ContinuousOn (fun p : Par × ℝ × ℝ => p.2.2) (softDomain F K uc η δ0) :=
        (continuous_snd.comp continuous_snd).continuousOn
      exact hc.congr fun p _ => congr_fun iteratedDerivWithin_zero _
    | 1 =>
      have h1 : EqOn (fun p : Par × ℝ × ℝ => iteratedDerivWithin 1 (fun u : ℝ => u) (Icc 0 (uc p.1 - η / 2)) p.2.2)
          (fun _ => 1) (softDomain F K uc η δ0) := by
        intro p hp
        dsimp only
        rw [iteratedDerivWithin_one, derivWithin_id' _ _ (uniqueDiffOn_Icc (huc_in p.1 hp.1).1 p.2.2 hp.2.2)]
      exact continuousOn_const.congr h1
    | 2 =>
      have h2 : EqOn (fun p : Par × ℝ × ℝ => iteratedDerivWithin 2 (fun u : ℝ => u) (Icc 0 (uc p.1 - η / 2)) p.2.2)
          (fun _ => 0) (softDomain F K uc η δ0) := by
        intro p hp
        dsimp only
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
        have heq : EqOn (derivWithin (fun u : ℝ => u) (Icc 0 (uc p.1 - η / 2))) (fun _ => 1) (Icc 0 (uc p.1 - η / 2)) :=
          fun v hv => derivWithin_id' _ _ (uniqueDiffOn_Icc (huc_in p.1 hp.1).1 v hv)
        rw [derivWithin_congr heq (heq hp.2.2), show (fun _ : ℝ => (1 : ℝ)) = Function.const ℝ 1 from rfl, derivWithin_const]
        rfl
      exact continuousOn_const.congr h2
  have hD2_X : HasContD2 (fun _ X _ => X) := by
    refine ⟨fun _ _ _ _ => contDiffOn_const, fun i hi => ?_⟩
    rcases i with _ | j
    · have hc : ContinuousOn (fun p : Par × ℝ × ℝ => p.2.1) (softDomain F K uc η δ0) :=
        (continuous_fst.comp continuous_snd).continuousOn
      exact hc.congr fun p _ => congr_fun iteratedDerivWithin_zero _
    · have h0 : EqOn (fun p : Par × ℝ × ℝ => iteratedDerivWithin (j + 1) (fun _ => p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2)
          (fun _ => 0) (softDomain F K uc η δ0) := by
        intro p hp
        dsimp only
        rw [iteratedDerivWithin_succ']
        have : derivWithin (fun _ : ℝ => p.2.1) (Icc 0 (uc p.1 - η / 2)) = fun _ => 0 := by
          ext v; rw [show (fun _ : ℝ => p.2.1) = Function.const ℝ p.2.1 from rfl, derivWithin_const]; rfl
        rw [this]
        exact iteratedDerivWithin_const_zero
      exact continuousOn_const.congr h0
  -- Helper for `iteratedDerivWithin` of order 1 and 2 of `f + g`, `f - g`, `f * g`, `f / g`, `sqrt f`, `log f`
  have hD2_add : ∀ {f1 f2}, HasContD2 f1 → HasContD2 f2 → HasContD2 (fun μ X u => f1 μ X u + f2 μ X u) := by
    intro f1 f2 h1 h2
    refine ⟨fun μ hμ X hX => (h1.1 μ hμ X hX).add (h2.1 μ hμ X hX), fun i hi => ?_⟩
    have heq : EqOn (fun p : Par × ℝ × ℝ => iteratedDerivWithin i (fun u => f1 p.1 p.2.1 u + f2 p.1 p.2.1 u) (Icc 0 (uc p.1 - η / 2)) p.2.2)
        (fun p : Par × ℝ × ℝ => iteratedDerivWithin i (f1 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2 +
          iteratedDerivWithin i (f2 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0) := by
      intro p hp
      exact iteratedDerivWithin_add hp.2.2 (uniqueDiffOn_Icc (huc_in p.1 hp.1).1)
        ((h1.1 p.1 hp.1 p.2.1 hp.2.1).contDiffWithinAt hp.2.2 |>.of_le (by exact_mod_cast hi : (i : WithTop ℕ∞) ≤ 2))
        ((h2.1 p.1 hp.1 p.2.1 hp.2.1).contDiffWithinAt hp.2.2 |>.of_le (by exact_mod_cast hi : (i : WithTop ℕ∞) ≤ 2))
    exact ((h1.2 i hi).add (h2.2 i hi)).congr heq
  have hD2_sub : ∀ {f1 f2}, HasContD2 f1 → HasContD2 f2 → HasContD2 (fun μ X u => f1 μ X u - f2 μ X u) := by
    intro f1 f2 h1 h2
    refine ⟨fun μ hμ X hX => (h1.1 μ hμ X hX).sub (h2.1 μ hμ X hX), fun i hi => ?_⟩
    have heq : EqOn (fun p : Par × ℝ × ℝ => iteratedDerivWithin i (fun u => f1 p.1 p.2.1 u - f2 p.1 p.2.1 u) (Icc 0 (uc p.1 - η / 2)) p.2.2)
        (fun p : Par × ℝ × ℝ => iteratedDerivWithin i (f1 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2 -
          iteratedDerivWithin i (f2 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0) := by
      intro p hp
      exact iteratedDerivWithin_sub hp.2.2 (uniqueDiffOn_Icc (huc_in p.1 hp.1).1)
        ((h1.1 p.1 hp.1 p.2.1 hp.2.1).contDiffWithinAt hp.2.2 |>.of_le (by exact_mod_cast hi : (i : WithTop ℕ∞) ≤ 2))
        ((h2.1 p.1 hp.1 p.2.1 hp.2.1).contDiffWithinAt hp.2.2 |>.of_le (by exact_mod_cast hi : (i : WithTop ℕ∞) ≤ 2))
    exact ((h1.2 i hi).sub (h2.2 i hi)).congr heq
  have hD2_mul : ∀ {f1 f2}, HasContD2 f1 → HasContD2 f2 → HasContD2 (fun μ X u => f1 μ X u * f2 μ X u) := by
    intro f1 f2 h1 h2
    refine ⟨fun μ hμ X hX => (h1.1 μ hμ X hX).mul (h2.1 μ hμ X hX), fun i hi => ?_⟩
    -- Leibniz rule: `iteratedDerivWithin i (f * g) = ∑ k ∈ range (i + 1), i.choose k * f^{(k)} * g^{(i - k)}`
    have heq : EqOn (fun p : Par × ℝ × ℝ => iteratedDerivWithin i (fun u => f1 p.1 p.2.1 u * f2 p.1 p.2.1 u) (Icc 0 (uc p.1 - η / 2)) p.2.2)
        (fun p : Par × ℝ × ℝ => ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
          iteratedDerivWithin k (f1 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2 *
          iteratedDerivWithin (i - k) (f2 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0) := by
      intro p hp
      have hcd1 := (h1.1 p.1 hp.1 p.2.1 hp.2.1).of_le (by exact_mod_cast hi : (i : WithTop ℕ∞) ≤ 2)
      have hcd2 := (h2.1 p.1 hp.1 p.2.1 hp.2.1).of_le (by exact_mod_cast hi : (i : WithTop ℕ∞) ≤ 2)
      -- Use `iteratedDerivWithin_mul` if available, or match `i = 0, 1, 2`
      match i with
      | 0 => simp [iteratedDerivWithin_zero]
      | 1 =>
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero, tsub_self,
          iteratedDerivWithin_one, iteratedDerivWithin_zero]
        have hd1 := (hcd1.differentiableOn (by norm_num) p.2.2 hp.2.2).hasDerivWithinAt
        have hd2 := (hcd2.differentiableOn (by norm_num) p.2.2 hp.2.2).hasDerivWithinAt
        have hdm := (hd1.mul hd2).derivWithin (uniqueDiffOn_Icc (huc_in p.1 hp.1).1 p.2.2 hp.2.2)
        change derivWithin (f1 p.1 p.2.1 * f2 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2 = _
        rw [hdm]
        ring
      | 2 =>
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero, tsub_self,
          show (2 : ℕ).choose 1 = 2 by rfl, Nat.cast_ofNat,
          iteratedDerivWithin_zero]
        have hud := uniqueDiffOn_Icc (huc_in p.1 hp.1).1
        have h1' : EqOn (derivWithin (fun u => f1 p.1 p.2.1 u * f2 p.1 p.2.1 u) (Icc 0 (uc p.1 - η / 2)))
            (fun u => derivWithin (f1 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) u * f2 p.1 p.2.1 u +
              f1 p.1 p.2.1 u * derivWithin (f2 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) u) (Icc 0 (uc p.1 - η / 2)) := by
          intro v hv
          have hd1 := (hcd1.differentiableOn (by norm_num) v hv).hasDerivWithinAt
          have hd2 := (hcd2.differentiableOn (by norm_num) v hv).hasDerivWithinAt
          exact (hd1.mul hd2).derivWithin (hud v hv)
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr h1' (h1' hp.2.2)]
        have hd1 := (hcd1.differentiableOn (by norm_num) p.2.2 hp.2.2).hasDerivWithinAt
        have hd2 := (hcd2.differentiableOn (by norm_num) p.2.2 hp.2.2).hasDerivWithinAt
        have hd1' : HasDerivWithinAt (derivWithin (f1 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)))
            (iteratedDerivWithin 2 (f1 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (Icc 0 (uc p.1 - η / 2)) p.2.2 := by
          rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
          have hcd1' : ContDiffOn ℝ ((1 : ℕ∞) + 1) (f1 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) := hcd1
          have := ((contDiffOn_succ_iff_derivWithin hud).mp hcd1').2.2
          exact (this.differentiableOn (by norm_num) p.2.2 hp.2.2).hasDerivWithinAt
        have hd2' : HasDerivWithinAt (derivWithin (f2 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)))
            (iteratedDerivWithin 2 (f2 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (Icc 0 (uc p.1 - η / 2)) p.2.2 := by
          rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
          have hcd2' : ContDiffOn ℝ ((1 : ℕ∞) + 1) (f2 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) := hcd2
          have := ((contDiffOn_succ_iff_derivWithin hud).mp hcd2').2.2
          exact (this.differentiableOn (by norm_num) p.2.2 hp.2.2).hasDerivWithinAt
        have hdm2 := ((hd1'.mul hd2).add (hd1.mul hd2')).derivWithin (hud p.2.2 hp.2.2)
        change derivWithin ((derivWithin (f1 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) * f2 p.1 p.2.1) +
            (f1 p.1 p.2.1 * derivWithin (f2 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)))) (Icc 0 (uc p.1 - η / 2)) p.2.2 = _
        rw [hdm2, iteratedDerivWithin_one, iteratedDerivWithin_one]
        ring
    refine ContinuousOn.congr ?_ heq
    have hsum : ∀ (S : Finset ℕ), (∀ k ∈ S, k ≤ 2) →
        ContinuousOn (fun p : Par × ℝ × ℝ => ∑ k ∈ S, (i.choose k : ℝ) *
          iteratedDerivWithin k (f1 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2 *
          iteratedDerivWithin (i - k) (f2 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simpa using continuousOn_const
      | @insert a S ha ih =>
        intro hS
        have h1' : ContinuousOn (fun p : Par × ℝ × ℝ => (i.choose a : ℝ) *
            iteratedDerivWithin a (f1 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2 *
            iteratedDerivWithin (i - a) (f2 p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0) :=
          (continuousOn_const.mul (h1.2 a (hS a (Finset.mem_insert_self a S)))).mul (h2.2 (i - a) (by omega))
        have h2' := ih (fun k hk => hS k (Finset.mem_insert_of_mem hk))
        exact (h1'.add h2').congr (fun p _ => by simp [Finset.sum_insert ha])
    exact hsum (Finset.range (i + 1)) (fun k hk => by have := Finset.mem_range.mp hk; omega)
  -- Composition with a `C^2` real function `φ` on an open set `V` (covers `inv`, `sqrt`, `log`!)
  have hD2_comp : ∀ {f : Par → ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {V : Set ℝ}, IsOpen V → ContDiffOn ℝ 2 φ V →
      HasContD2 f → (∀ p ∈ softDomain F K uc η δ0, f p.1 p.2.1 p.2.2 ∈ V) →
      HasContD2 (fun μ X u => φ (f μ X u)) := by
    intro f φ V hV hφ hf hmem
    refine ⟨fun μ hμ X hX => hφ.comp (hf.1 μ hμ X hX) (fun u hu => hmem (μ, X, u) ⟨hμ, hX, hu⟩), fun i hi => ?_⟩
    have hφ2 : ContDiffOn ℝ ((1 : ℕ∞) + 1) φ V := hφ
    have hφ'cd : ContDiffOn ℝ 1 (deriv φ) V :=
      ((contDiffOn_succ_iff_derivWithin hV.uniqueDiffOn).mp hφ2).2.2.congr
        (fun x hx => (derivWithin_of_isOpen hV hx).symm)
    have hφ'c : ContinuousOn (deriv φ) V := hφ'cd.continuousOn
    have hφ''c : ContinuousOn (deriv (deriv φ)) V := by
      have h1 : ContDiffOn ℝ ((0 : ℕ∞) + 1) (deriv φ) V := hφ'cd
      exact ((contDiffOn_succ_iff_derivWithin hV.uniqueDiffOn).mp h1).2.2.continuousOn.congr
        (fun x hx => (derivWithin_of_isOpen hV hx).symm)
    have hf0 := hf.2 0 (by omega)
    simp only [iteratedDerivWithin_zero] at hf0
    match i with
    | 0 =>
      have hc : ContinuousOn (fun p : Par × ℝ × ℝ => φ (f p.1 p.2.1 p.2.2)) (softDomain F K uc η δ0) :=
        hφ.continuousOn.comp hf0 hmem
      exact hc.congr fun p _ => congr_fun iteratedDerivWithin_zero _
    | 1 =>
      have heq : EqOn (fun p : Par × ℝ × ℝ => iteratedDerivWithin 1 (fun u => φ (f p.1 p.2.1 u)) (Icc 0 (uc p.1 - η / 2)) p.2.2)
          (fun p : Par × ℝ × ℝ => deriv φ (f p.1 p.2.1 p.2.2) *
            iteratedDerivWithin 1 (f p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0) := by
        intro p hp
        dsimp only
        have hud := uniqueDiffOn_Icc (huc_in p.1 hp.1).1
        have hφd := (hφ.differentiableOn (by norm_num) (f p.1 p.2.1 p.2.2) (hmem p hp)).differentiableAt (hV.mem_nhds (hmem p hp))
        have hfd := ((hf.1 p.1 hp.1 p.2.1 hp.2.1).differentiableOn (by norm_num) p.2.2 hp.2.2).hasDerivWithinAt
        rw [iteratedDerivWithin_one, iteratedDerivWithin_one]
        exact (hφd.hasDerivAt.comp_hasDerivWithinAt p.2.2 hfd).derivWithin (hud p.2.2 hp.2.2)
      exact ((hφ'c.comp hf0 hmem).mul (hf.2 1 (by omega))).congr heq
    | 2 =>
      have heq : EqOn (fun p : Par × ℝ × ℝ => iteratedDerivWithin 2 (fun u => φ (f p.1 p.2.1 u)) (Icc 0 (uc p.1 - η / 2)) p.2.2)
          (fun p : Par × ℝ × ℝ => deriv (deriv φ) (f p.1 p.2.1 p.2.2) *
            iteratedDerivWithin 1 (f p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2 ^ 2 +
            deriv φ (f p.1 p.2.1 p.2.2) *
            iteratedDerivWithin 2 (f p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0) := by
        intro p hp
        dsimp only
        have hud := uniqueDiffOn_Icc (huc_in p.1 hp.1).1
        have h1' : EqOn (derivWithin (fun u => φ (f p.1 p.2.1 u)) (Icc 0 (uc p.1 - η / 2)))
            (fun u => deriv φ (f p.1 p.2.1 u) * derivWithin (f p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) u)
            (Icc 0 (uc p.1 - η / 2)) := by
          intro v hv
          have hφd := (hφ.differentiableOn (by norm_num) (f p.1 p.2.1 v) (hmem (p.1, p.2.1, v) ⟨hp.1, hp.2.1, hv⟩)).differentiableAt
            (hV.mem_nhds (hmem (p.1, p.2.1, v) ⟨hp.1, hp.2.1, hv⟩))
          have hfd := ((hf.1 p.1 hp.1 p.2.1 hp.2.1).differentiableOn (by norm_num) v hv).hasDerivWithinAt
          exact (hφd.hasDerivAt.comp_hasDerivWithinAt v hfd).derivWithin (hud v hv)
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr h1' (h1' hp.2.2)]
        have hφ'd := (hφ'cd.differentiableOn (by norm_num) (f p.1 p.2.1 p.2.2) (hmem p hp)).differentiableAt (hV.mem_nhds (hmem p hp))
        have hfd := ((hf.1 p.1 hp.1 p.2.1 hp.2.1).differentiableOn (by norm_num) p.2.2 hp.2.2).hasDerivWithinAt
        have hfd' : HasDerivWithinAt (derivWithin (f p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)))
            (iteratedDerivWithin 2 (f p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (Icc 0 (uc p.1 - η / 2)) p.2.2 := by
          rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
          have hcd2 : ContDiffOn ℝ ((1 : ℕ∞) + 1) (f p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) := hf.1 p.1 hp.1 p.2.1 hp.2.1
          have := ((contDiffOn_succ_iff_derivWithin hud).mp hcd2).2.2
          exact (this.differentiableOn (by norm_num) p.2.2 hp.2.2).hasDerivWithinAt
        have hcomp_d := hφ'd.hasDerivAt.comp_hasDerivWithinAt p.2.2 hfd
        have hdm := (hcomp_d.mul hfd').derivWithin (hud p.2.2 hp.2.2)
        change derivWithin ((deriv φ ∘ f p.1 p.2.1) * derivWithin (f p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)))
            (Icc 0 (uc p.1 - η / 2)) p.2.2 = _
        rw [hdm, iteratedDerivWithin_one]
        simp only [Function.comp_apply]
        ring
      exact (((hφ''c.comp hf0 hmem).mul ((hf.2 1 (by omega)).pow 2)).add
        ((hφ'c.comp hf0 hmem).mul (hf.2 2 (by omega)))).congr heq
  -- Now establish `HasContD2` for `G0`, `B0`, `softPhysA`, `gInt`, `Y`, and `u ↦ Φ(u, Y u)`!
  have hcd_sqrt : ContDiffOn ℝ 2 Real.sqrt (Ioi 0) :=
    contDiffOn_id.sqrt (fun x hx => ne_of_gt hx)
  have hcd_inv : ContDiffOn ℝ 2 Inv.inv (Ioi (0 : ℝ)) :=
    contDiffOn_id.inv (fun x hx => ne_of_gt hx)
  have hcd_log : ContDiffOn ℝ 2 Real.log (Ioi 0) :=
    contDiffOn_id.log (fun x hx => ne_of_gt hx)
  have hD2_G : HasContD2 (fun μ _ u => F.G 0 μ u) :=
    ⟨fun μ hμ _ _ => ((hR.1.1 μ hμ).of_le (by norm_num)).mono (Icc_subset_Icc le_rfl (huc_in μ hμ).2.le), hGd_cont⟩
  have hD2_B : HasContD2 (fun μ _ u => F.B 0 μ u) :=
    ⟨fun μ hμ _ _ => ((hR.2.1 μ hμ).of_le (by norm_num)).mono (Icc_subset_Icc le_rfl (huc_in μ hμ).2.le), hBd_cont⟩
  have hD2_sqrt_LG : HasContD2 (fun μ _ u => Real.sqrt ((F.L - u) * F.G 0 μ u)) :=
    hD2_comp isOpen_Ioi hcd_sqrt
      (hD2_mul (hD2_sub (hD2_const F.L) hD2_u) hD2_G)
      (fun p hp => mul_pos (by linarith [hp.2.2.2, (huc_in p.1 hp.1).2])
        (hGpos p.1 hp.1 p.2.2 ⟨hp.2.2.1, hp.2.2.2.trans (huc_in p.1 hp.1).2.le⟩))
  have hD2_a : HasContD2 (fun μ X u => softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u) := by
    have hinv : HasContD2 (fun μ _ u => (2 * Real.sqrt ((F.L - u) * F.G 0 μ u))⁻¹) :=
      hD2_comp isOpen_Ioi hcd_inv
        (hD2_mul (hD2_const 2) hD2_sqrt_LG)
        (fun p hp => by
          have h1 : 0 < (F.L - p.2.2) * F.G 0 p.1 p.2.2 :=
            mul_pos (by linarith [hp.2.2.2, (huc_in p.1 hp.1).2])
              (hGpos p.1 hp.1 p.2.2 ⟨hp.2.2.1, hp.2.2.2.trans (huc_in p.1 hp.1).2.le⟩)
          exact mul_pos (by norm_num) (Real.sqrt_pos.mpr h1))
    simpa [softPhysA, div_eq_mul_inv] using hD2_mul (hD2_sub hD2_X hD2_B) hinv
  have hD2_gInt : HasContD2 (fun μ X u => gInt (μ, X, u)) := by
    have hsq : HasContD2 (fun μ X u => Real.sqrt (softPhysA F.L (F.G 0 μ) (F.B 0 μ) X u ^ 2 - u)) := by
      have h1 := hD2_comp isOpen_Ioi hcd_sqrt
        (hD2_sub (hD2_mul hD2_a hD2_a) hD2_u)
        (fun p hp => by
          have hsq' := (softPhysA_pos_and_sq_gt (lt_of_le_of_lt hp.2.2.2 (huc_in p.1 hp.1).2)
            (hGpos p.1 hp.1 p.2.2 ⟨hp.2.2.1, hp.2.2.2.trans (huc_in p.1 hp.1).2.le⟩)
            (hgeom p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).1 (hgeom p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).2).2
          show 0 < softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2.1 p.2.2 * softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2.1 p.2.2 - p.2.2
          nlinarith only [hsq'])
      simpa only [sq] using h1
    have hlog := hD2_comp isOpen_Ioi hcd_log
      (hD2_add hD2_a hsq)
      (fun p hp => by
        have h1 := (softPhysA_pos_and_sq_gt (lt_of_le_of_lt hp.2.2.2 (huc_in p.1 hp.1).2)
          (hGpos p.1 hp.1 p.2.2 ⟨hp.2.2.1, hp.2.2.2.trans (huc_in p.1 hp.1).2.le⟩)
          (hgeom p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).1 (hgeom p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).2).1
        show 0 < softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2.1 p.2.2 +
          Real.sqrt (softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2.1 p.2.2 ^ 2 - p.2.2)
        positivity)
    exact hlog
  -- Now bootstrap continuity of `iteratedDerivWithin i (Y μ X)` for `i = 0, 1, 2, 3` on `softDomain`!
  have hY_d0 : ContinuousOn (fun p : Par × ℝ × ℝ =>
      iteratedDerivWithin 0 (Y p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0) := by
    simpa [iteratedDerivWithin_zero] using hY_cont
  -- `Y'` equals `2 * (log(Y + √(Y^2 - 4u)) - log 2 - gInt) / √(Y^2 - 4u)` on `softDomain`
  have hY_d1_eq : ∀ p ∈ softDomain F K uc η δ0,
      iteratedDerivWithin 1 (Y p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2 =
        2 * (Real.log (Y p.1 p.2.1 p.2.2 + Real.sqrt (Y p.1 p.2.1 p.2.2 ^ 2 - 4 * p.2.2)) -
          Real.log 2 - gInt p) / Real.sqrt (Y p.1 p.2.1 p.2.2 ^ 2 - 4 * p.2.2) := by
    intro p hp
    rw [iteratedDerivWithin_one, (hY_ode p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).derivWithin
      (uniqueDiffOn_Icc (huc_in p.1 hp.1).1 p.2.2 hp.2.2)]
    simp only [Φ, gInt]
    have hpos1 : 0 < Y p.1 p.2.1 p.2.2 + Real.sqrt (Y p.1 p.2.1 p.2.2 ^ 2 - 4 * p.2.2) := by
      have := (hY_forb p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).2; positivity
    have hpos2 : 0 < softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2.1 p.2.2 +
        Real.sqrt (softPhysA F.L (F.G 0 p.1) (F.B 0 p.1) p.2.1 p.2.2 ^ 2 - p.2.2) := by
      have h1 := (softPhysA_pos_and_sq_gt (lt_of_le_of_lt hp.2.2.2 (huc_in p.1 hp.1).2)
        (hGpos p.1 hp.1 p.2.2 ⟨hp.2.2.1, hp.2.2.2.trans (huc_in p.1 hp.1).2.le⟩)
        (hgeom p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).1 (hgeom p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).2).1
      positivity
    rw [Real.log_div hpos1.ne' (by positivity), Real.log_mul (by norm_num) hpos2.ne']
    ring
  have hY_d1 : ContinuousOn (fun p : Par × ℝ × ℝ =>
      iteratedDerivWithin 1 (Y p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0) := by
    refine ContinuousOn.congr ?_ hY_d1_eq
    have hu_dom : ContinuousOn (fun p : Par × ℝ × ℝ => p.2.2) (softDomain F K uc η δ0) :=
      (continuous_snd.comp continuous_snd).continuousOn
    have hsqY : ContinuousOn (fun p : Par × ℝ × ℝ => Real.sqrt (Y p.1 p.2.1 p.2.2 ^ 2 - 4 * p.2.2)) (softDomain F K uc η δ0) :=
      ((hY_cont.pow 2).sub (continuousOn_const.mul hu_dom)).sqrt
    have hlogY : ContinuousOn (fun p : Par × ℝ × ℝ =>
        Real.log (Y p.1 p.2.1 p.2.2 + Real.sqrt (Y p.1 p.2.1 p.2.2 ^ 2 - 4 * p.2.2))) (softDomain F K uc η δ0) :=
      (hY_cont.add hsqY).log (fun p hp => by
        have := (hY_forb p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).2
        exact (by positivity : 0 < Y p.1 p.2.1 p.2.2 + Real.sqrt (Y p.1 p.2.1 p.2.2 ^ 2 - 4 * p.2.2)).ne')
    refine (continuousOn_const.mul ((hlogY.sub continuousOn_const).sub hgInt_cont)).div hsqY ?_
    intro p hp
    have h4 : 0 < Y p.1 p.2.1 p.2.2 ^ 2 - 4 * p.2.2 := by linarith [(hY_forb p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).1]
    exact (Real.sqrt_pos.mpr h4).ne'
  -- To get `i = 2`, differentiate `Y' = RHS` once; to get `i = 3`, we have `HasContD2 Y`, so `HasContD2 RHS`, hence `i = 3` is `iteratedDerivWithin 2 RHS`!
  -- First prove `Y''` is continuous on `softDomain` by differentiating `Y' = 2 * (log(Y + S) - log 2 - gInt) / S`:
  -- Wait: notice `Y' = 2 * (log(Y + S) - log 2 - gInt) / S` gives `Y''` as an explicit function of `Y, Y', u, gInt, gInt'`!
  have hY_d2 : ContinuousOn (fun p : Par × ℝ × ℝ =>
      iteratedDerivWithin 2 (Y p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0) := by
    -- Express `Y''` explicitly from `derivWithin` of `2 * (log(Y + S) - log 2 - gInt) / S`
    let S_fn : Par × ℝ × ℝ → ℝ := fun p => Real.sqrt (Y p.1 p.2.1 p.2.2 ^ 2 - 4 * p.2.2)
    let N_fn : Par × ℝ × ℝ → ℝ := fun p =>
      2 * (Real.log (Y p.1 p.2.1 p.2.2 + S_fn p) - Real.log 2 - gInt p)
    let Y1_fn : Par × ℝ × ℝ → ℝ := fun p => iteratedDerivWithin 1 (Y p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2
    let g1_fn : Par × ℝ × ℝ → ℝ := fun p => iteratedDerivWithin 1 (fun u => gInt (p.1, p.2.1, u)) (Icc 0 (uc p.1 - η / 2)) p.2.2
    let S1_fn : Par × ℝ × ℝ → ℝ := fun p => (Y p.1 p.2.1 p.2.2 * Y1_fn p - 2) / S_fn p
    let N1_fn : Par × ℝ × ℝ → ℝ := fun p => 2 * ((Y1_fn p + S1_fn p) / (Y p.1 p.2.1 p.2.2 + S_fn p) - g1_fn p)
    have heq2 : EqOn (fun p : Par × ℝ × ℝ => iteratedDerivWithin 2 (Y p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2)
        (fun p : Par × ℝ × ℝ => (N1_fn p * S_fn p - N_fn p * S1_fn p) / S_fn p ^ 2) (softDomain F K uc η δ0) := by
      intro p hp
      set u2 := uc p.1 - η / 2
      have hud := uniqueDiffOn_Icc (huc_in p.1 hp.1).1
      have hdeq : EqOn (derivWithin (Y p.1 p.2.1) (Icc 0 u2))
          (fun u => N_fn (p.1, p.2.1, u) / S_fn (p.1, p.2.1, u)) (Icc 0 u2) := by
        intro v hv
        rw [← iteratedDerivWithin_one]
        exact hY_d1_eq (p.1, p.2.1, v) ⟨hp.1, hp.2.1, hv⟩
      dsimp only
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hdeq (hdeq hp.2.2)]
      have hYd : HasDerivWithinAt (Y p.1 p.2.1) (Y1_fn p) (Icc 0 u2) p.2.2 := by
        have h1 := ((hY_cd3 p.1 hp.1 p.2.1 hp.2.1).differentiableOn (by norm_num) p.2.2 hp.2.2).hasDerivWithinAt
        simpa only [Y1_fn, iteratedDerivWithin_one] using h1
      have hSpos : 0 < S_fn p := Real.sqrt_pos.mpr (by linarith [(hY_forb p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).1])
      have hSd : HasDerivWithinAt (fun u => S_fn (p.1, p.2.1, u)) (S1_fn p) (Icc 0 u2) p.2.2 := by
        have h1 : HasDerivWithinAt (fun u => Y p.1 p.2.1 u ^ 2 - 4 * u) (2 * Y p.1 p.2.1 p.2.2 * Y1_fn p - 4) (Icc 0 u2) p.2.2 := by
          have h0 := (hYd.pow 2).sub ((hasDerivWithinAt_id p.2.2 (Icc 0 u2)).const_mul 4)
          refine h0.congr_deriv ?_; ring
        have h2 := h1.sqrt (by linarith [(hY_forb p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).1])
        refine h2.congr_deriv ?_
        simp only [S1_fn, S_fn]; ring
      have hgd : HasDerivWithinAt (fun u => gInt (p.1, p.2.1, u)) (g1_fn p) (Icc 0 u2) p.2.2 := by
        have h1 := ((hD2_gInt.1 p.1 hp.1 p.2.1 hp.2.1).differentiableOn (by norm_num) p.2.2 hp.2.2).hasDerivWithinAt
        simpa only [g1_fn, iteratedDerivWithin_one] using h1
      have hYSpos : 0 < Y p.1 p.2.1 p.2.2 + S_fn p := by
        have := (hY_forb p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).2; positivity
      have hNd : HasDerivWithinAt (fun u => N_fn (p.1, p.2.1, u)) (N1_fn p) (Icc 0 u2) p.2.2 := by
        have hlogd := (hYd.add hSd).log hYSpos.ne'
        have hsubd := (hlogd.sub_const (Real.log 2)).sub hgd
        simpa [N_fn, N1_fn] using hsubd.const_mul 2
      exact (hNd.div hSd hSpos.ne').derivWithin (hud p.2.2 hp.2.2)
    refine ContinuousOn.congr ?_ heq2
    have hu_dom : ContinuousOn (fun p : Par × ℝ × ℝ => p.2.2) (softDomain F K uc η δ0) :=
      (continuous_snd.comp continuous_snd).continuousOn
    have hS_cont : ContinuousOn S_fn (softDomain F K uc η δ0) :=
      ((hY_cont.pow 2).sub (continuousOn_const.mul hu_dom)).sqrt
    have hS_ne : ∀ p ∈ softDomain F K uc η δ0, S_fn p ≠ 0 := fun p hp =>
      (Real.sqrt_pos.mpr (by linarith [(hY_forb p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).1])).ne'
    have hYS_ne : ∀ p ∈ softDomain F K uc η δ0, Y p.1 p.2.1 p.2.2 + S_fn p ≠ 0 := fun p hp => by
      have := (hY_forb p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).2; positivity
    have hN_cont : ContinuousOn N_fn (softDomain F K uc η δ0) :=
      continuousOn_const.mul ((((hY_cont.add hS_cont).log hYS_ne).sub continuousOn_const).sub hgInt_cont)
    have hS1_cont : ContinuousOn S1_fn (softDomain F K uc η δ0) :=
      ((hY_cont.mul hY_d1).sub continuousOn_const).div hS_cont hS_ne
    have hN1_cont : ContinuousOn N1_fn (softDomain F K uc η δ0) :=
      continuousOn_const.mul (((hY_d1.add hS1_cont).div (hY_cont.add hS_cont) hYS_ne).sub (hD2_gInt.2 1 (by omega)))
    exact ((hN1_cont.mul hS_cont).sub (hN_cont.mul hS1_cont)).div (hS_cont.pow 2) (fun p hp => pow_ne_zero 2 (hS_ne p hp))
  -- Now we have `HasContD2 Y`, so `HasContD2 (fun μ X u => Φ μ X (u, Y μ X u))`, which gives `i = 3`!
  have hD2_Y : HasContD2 Y :=
    ⟨fun μ hμ X hX => (hY_cd3 μ hμ X hX).of_le (by norm_num), fun i hi => by
      match i with
      | 0 => exact hY_d0
      | 1 => exact hY_d1
      | 2 => exact hY_d2⟩
  have hD2_rhs : HasContD2 (fun μ X u =>
      2 * (Real.log (Y μ X u + Real.sqrt (Y μ X u ^ 2 - 4 * u)) - Real.log 2 - gInt (μ, X, u)) /
        Real.sqrt (Y μ X u ^ 2 - 4 * u)) := by
    have hsqY : HasContD2 (fun μ X u => Real.sqrt (Y μ X u ^ 2 - 4 * u)) := by
      have h1 := hD2_comp isOpen_Ioi hcd_sqrt
        (hD2_sub (hD2_mul hD2_Y hD2_Y) (hD2_mul (hD2_const 4) hD2_u))
        (fun p hp => by
          have := (hY_forb p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).1
          show 0 < Y p.1 p.2.1 p.2.2 * Y p.1 p.2.1 p.2.2 - 4 * p.2.2
          nlinarith only [this, hcF_pos])
      simpa only [sq] using h1
    have hlogY : HasContD2 (fun μ X u => Real.log (Y μ X u + Real.sqrt (Y μ X u ^ 2 - 4 * u))) :=
      hD2_comp isOpen_Ioi hcd_log
        (hD2_add hD2_Y hsqY)
        (fun p hp => by
          have := (hY_forb p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).2
          show 0 < Y p.1 p.2.1 p.2.2 + Real.sqrt (Y p.1 p.2.1 p.2.2 ^ 2 - 4 * p.2.2)
          positivity)
    have hinvS : HasContD2 (fun μ X u => (Real.sqrt (Y μ X u ^ 2 - 4 * u))⁻¹) :=
      hD2_comp isOpen_Ioi hcd_inv
        hsqY
        (fun p hp => Real.sqrt_pos.mpr (by linarith [(hY_forb p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).1]))
    simpa [div_eq_mul_inv] using hD2_mul (hD2_mul (hD2_const 2) (hD2_sub (hD2_sub hlogY (hD2_const (Real.log 2))) hD2_gInt)) hinvS
  have hY_d3 : ContinuousOn (fun p : Par × ℝ × ℝ =>
      iteratedDerivWithin 3 (Y p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0) := by
    have heq3 : EqOn (fun p : Par × ℝ × ℝ => iteratedDerivWithin 3 (Y p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2)
        (fun p : Par × ℝ × ℝ => iteratedDerivWithin 2
          (fun u => 2 * (Real.log (Y p.1 p.2.1 u + Real.sqrt (Y p.1 p.2.1 u ^ 2 - 4 * u)) - Real.log 2 - gInt (p.1, p.2.1, u)) /
            Real.sqrt (Y p.1 p.2.1 u ^ 2 - 4 * u)) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0) := by
      intro p hp
      dsimp only
      rw [iteratedDerivWithin_succ']
      exact iteratedDerivWithin_congr (fun v hv => by
        rw [← iteratedDerivWithin_one]
        exact hY_d1_eq (p.1, p.2.1, v) ⟨hp.1, hp.2.1, hv⟩) hp.2.2
    exact (hD2_rhs.2 2 (by omega)).congr heq3
  -- Uniform bound `C3` from compactness of `softDomain`
  have hbd : ∀ i ≤ 3, ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ p ∈ softDomain F K uc η δ0,
      |iteratedDerivWithin i (Y p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2| ≤ Mi := by
    intro i hi
    have hci : ContinuousOn (fun p : Par × ℝ × ℝ =>
        iteratedDerivWithin i (Y p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2) (softDomain F K uc η δ0) := by
      match i with
      | 0 => exact hY_d0
      | 1 => exact hY_d1
      | 2 => exact hY_d2
      | 3 => exact hY_d3
    rcases (softDomain F K uc η δ0).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun p hp => by rw [hemp] at hp; exact hp.elim⟩
    · obtain ⟨M, hM⟩ := hDom.exists_bound_of_continuousOn hci
      refine ⟨max M 0, le_max_right _ _, fun p hp => ?_⟩
      have h1 : |iteratedDerivWithin i (Y p.1 p.2.1) (Icc 0 (uc p.1 - η / 2)) p.2.2| ≤ M := by
        simpa [Real.norm_eq_abs] using hM p hp
      exact h1.trans (le_max_left _ _)
  obtain ⟨M0, hM0, h0⟩ := hbd 0 (by omega)
  obtain ⟨M1, hM1, h1⟩ := hbd 1 (by omega)
  obtain ⟨M2, hM2, h2⟩ := hbd 2 (by omega)
  obtain ⟨M3, hM3, h3⟩ := hbd 3 (by omega)
  set C3 := max (max M0 M1) (max M2 M3)
  have hC3_nn : 0 ≤ C3 := le_trans hM0 ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨Y, cF, CY, C3, hcF_pos, hCY_nn, hC3_nn, hY_forb, hY_le, hmatch, hY_cont, ?_⟩
  intro μ hμ X hX
  refine ⟨hY_cd3 μ hμ X hX, fun i hi u hu => ?_⟩
  match i with
  | 0 => exact (h0 (μ, X, u) ⟨hμ, hX, hu⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  | 1 => exact (h1 (μ, X, u) ⟨hμ, hX, hu⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  | 2 => exact (h2 (μ, X, u) ⟨hμ, hX, hu⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  | 3 => exact (h3 (μ, X, u) ⟨hμ, hX, hu⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_soft_weber_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.exists_soft_weber_coord

end FormalResearch.JacobiEigenvectors.Charts
