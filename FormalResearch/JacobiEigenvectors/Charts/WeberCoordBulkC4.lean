module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkC4Osc
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkC4Forb
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkC4Turn

/-!
# Paper J, Phase III P2a: global bulk Weber–Langer coordinate with `C^4` jets

**Headline** `exists_bulk_weber_coord_C4` (gaps G1, G2, G3 of the Phase III bulk package): under
`PrincipalReg F K 5` the coordinate `Y = bulkWeberY F` of `exists_bulk_weber_coord` is `C^4` in `u` on
`[0, c + σ]`, with jointly continuous `u`-derivatives up to order `4` in `(μ, X, u)`, uniform derivative
bounds up to order `4`, and a `C^4` Hestenes extension `bulkWeberYExt` to `[-(c + σ)/16, c + σ]`
with the same bounds (`lem:smo-budget` (b), `prop:cha-halfrow`).

Route.  The `C^3` coordinate of `exists_bulk_weber_coord` is bootstrapped one order in each of the three regimes
(oscillatory `u > u_-`, forbidden `u < u_- - x0/2`, turn collar `|u - u_-| < x0`) by the jet calculus
`JetFam` of `WeberCoordBulkC4Jets.lean` (implicit bootstrapping `JetFam.implicit`; scaled parametric integrals
`JetFam.integral`), and the local windows are glued by `jetFam_global_of_local`.  Uniform bounds follow from
joint continuity of the jets on the compact `K × [Jlo, Jhi] × [0, c + σ]`.  Only the turn collar needs the fifth
order of `PrincipalReg` (the Hadamard quotient `q_1` loses one derivative); the other two regimes need `4`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA

section Assembly

variable {Par : Type*} [TopologicalSpace Par]

/-- The `C^4` Hestenes extension of the bulk coordinate past `u = 0` (`G3`: the row-0 defect evaluates `Y` at
`-h/2`). -/
def bulkWeberYExt (F : SymbolFamily Par) (μ : Par) (X : ℝ) : ℝ → ℝ := hestenes4 (bulkWeberY F μ X)

/-- Hestenes reflection of a `C^4` function with bounded jets: `C^4` on `[-(T/16), T]` with jets bounded by
`20 · 16^4 · M`. -/
lemma hestenes4_c4_bound {f : ℝ → ℝ} {T M : ℝ} (hT : 0 < T) (hf : ContDiffOn ℝ 4 f (Icc 0 T))
    (hM : ∀ k ≤ 4, ∀ u ∈ Icc 0 T, |iteratedDerivWithin k f (Icc 0 T) u| ≤ M) :
    ContDiffOn ℝ 4 (hestenes4 f) (Icc (-(T / 16)) T) ∧
    (∀ u ∈ Icc 0 T, hestenes4 f u = f u) ∧
    ∀ k ≤ 4, ∀ u ∈ Icc (-(T / 16)) T,
      |iteratedDerivWithin k (hestenes4 f) (Icc (-(T / 16)) T) u| ≤ 20 * 16 ^ 4 * M := by
  obtain ⟨hcd, hder⟩ := hestenes4_contDiffOn hT hf
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by norm_num) 0 ⟨le_rfl, hT.le⟩)
  refine ⟨hcd, fun u hu => hestenes4_of_nonneg f hu.1, fun k hk u hu => ?_⟩
  rw [hder k hk u hu]
  split_ifs with h0
  · have := hM k hk u ⟨h0, hu.2⟩
    nlinarith [abs_nonneg (iteratedDerivWithin k f (Icc 0 T) u)]
  · push Not at h0
    have hu1 : -u ∈ Icc 0 T := ⟨by linarith, by linarith [hu.1]⟩
    have hu2 : -2 * u ∈ Icc 0 T := ⟨by linarith, by linarith [hu.1]⟩
    have hu4 : -4 * u ∈ Icc 0 T := ⟨by linarith, by linarith [hu.1]⟩
    have hu8 : -8 * u ∈ Icc 0 T := ⟨by linarith, by linarith [hu.1]⟩
    have hu16 : -16 * u ∈ Icc 0 T := ⟨by linarith, by linarith [hu.1]⟩
    have b1 := hM k hk _ hu1
    have b2 := hM k hk _ hu2
    have b4 := hM k hk _ hu4
    have b8 := hM k hk _ hu8
    have b16 := hM k hk _ hu16
    set d1 := iteratedDerivWithin k f (Icc 0 T) (-u)
    set d2 := iteratedDerivWithin k f (Icc 0 T) (-2 * u)
    set d4 := iteratedDerivWithin k f (Icc 0 T) (-4 * u)
    set d8 := iteratedDerivWithin k f (Icc 0 T) (-8 * u)
    set d16 := iteratedDerivWithin k f (Icc 0 T) (-16 * u)
    have p1 : |(-1 : ℝ) ^ k| ≤ 16 ^ 4 := by
      rw [abs_pow, abs_neg, abs_one, one_pow]; norm_num
    have pw : ∀ c : ℝ, 1 ≤ |c| → |c| ≤ 16 → |c ^ k| ≤ 16 ^ 4 := by
      intro c h1 h2
      rw [abs_pow]
      calc |c| ^ k ≤ 16 ^ k := pow_le_pow_left₀ (abs_nonneg _) h2 k
        _ ≤ 16 ^ 4 := pow_le_pow_right₀ (by norm_num) hk
    have p2 := pw (-2) (by norm_num) (by norm_num)
    have p4 := pw (-4) (by norm_num) (by norm_num)
    have p8 := pw (-8) (by norm_num) (by norm_num)
    have p16 := pw (-16) (by norm_num) (by norm_num)
    have t1 : |(51 / 7 : ℝ) * (-1) ^ k * d1| ≤ 51 / 7 * 16 ^ 4 * M := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 51 / 7)]
      have := mul_le_mul p1 b1 (abs_nonneg _) (by positivity)
      nlinarith
    have t2 : |(255 / 28 : ℝ) * (-2) ^ k * d2| ≤ 255 / 28 * 16 ^ 4 * M := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 255 / 28)]
      have := mul_le_mul p2 b2 (abs_nonneg _) (by positivity)
      nlinarith
    have t4 : |(51 / 16 : ℝ) * (-4) ^ k * d4| ≤ 51 / 16 * 16 ^ 4 * M := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 51 / 16)]
      have := mul_le_mul p4 b4 (abs_nonneg _) (by positivity)
      nlinarith
    have t8 : |(85 / 224 : ℝ) * (-8) ^ k * d8| ≤ 85 / 224 * 16 ^ 4 * M := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 85 / 224)]
      have := mul_le_mul p8 b8 (abs_nonneg _) (by positivity)
      nlinarith
    have t16 : |(3 / 224 : ℝ) * (-16) ^ k * d16| ≤ 3 / 224 * 16 ^ 4 * M := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 224)]
      have := mul_le_mul p16 b16 (abs_nonneg _) (by positivity)
      nlinarith
    have e1 := abs_sub ((51 / 7 : ℝ) * (-1) ^ k * d1) ((255 / 28 : ℝ) * (-2) ^ k * d2)
    have e2 := abs_add_le ((51 / 7 : ℝ) * (-1) ^ k * d1 - (255 / 28 : ℝ) * (-2) ^ k * d2)
      ((51 / 16 : ℝ) * (-4) ^ k * d4)
    have e3 := abs_sub ((51 / 7 : ℝ) * (-1) ^ k * d1 - (255 / 28 : ℝ) * (-2) ^ k * d2 +
      (51 / 16 : ℝ) * (-4) ^ k * d4) ((85 / 224 : ℝ) * (-8) ^ k * d8)
    have e4 := abs_add_le ((51 / 7 : ℝ) * (-1) ^ k * d1 - (255 / 28 : ℝ) * (-2) ^ k * d2 +
      (51 / 16 : ℝ) * (-4) ^ k * d4 - (85 / 224 : ℝ) * (-8) ^ k * d8) ((3 / 224 : ℝ) * (-16) ^ k * d16)
    linarith [t1, t2, t4, t8, t16]

/-- **Phase III bulk package P2a (gaps G1, G2, G3): the global bulk Weber–Langer coordinate is `C^4`.**

Under the hypotheses of `exists_bulk_weber_coord` but with `PrincipalReg F K 5`, the coordinate
`Y := bulkWeberY F` and turning-point factor `Hz := bulkWeberHz F` satisfy all the conclusions of
`exists_bulk_weber_coord` (`turn_eq`, `Hz_lb`, `matchF`, `matchO`, `Y_bound`, joint continuity), and moreover
- `ContDiffOn ℝ 4 (Y μ X) (Icc 0 (c + σ))` for every `(μ, X)` (G1),
- joint continuity of `(μ, X, u) ↦ iteratedDerivWithin k (Y μ X) (Icc 0 (c + σ)) u` on
  `(K × [Jlo, Jhi]) × [0, c + σ]` for every `k ≤ 4` (G2),
- uniform bounds `|iteratedDerivWithin k (Y μ X) (Icc 0 (c + σ)) u| ≤ M_Y` for `k ≤ 4`,
- the Hestenes extension `bulkWeberYExt F μ X` (equal to `Y` on `[0, c + σ]`) is `C^4` on
  `[-((c + σ) / 16), c + σ]` with `|iteratedDerivWithin k _ _ u| ≤ M_ext` for `k ≤ 4` (G3).
(`prop:cha-halfrow`, `lem:cha-weber-coord`, `eq:tha-matchF`, `eq:tha-matchO`, `eq:smo-SWC.15`,
`lem:smo-budget` (b).) -/
theorem exists_bulk_weber_coord_C4 {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 5)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) :
    ∃ (cH CY M_Y M_ext : ℝ), 0 < cH ∧ 0 ≤ M_Y ∧ 0 ≤ M_ext ∧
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
      ContinuousOn (fun q : (Par × ℝ) × ℝ => bulkWeberY F q.1.1 q.1.2 q.2)
        ((K ×ˢ Icc Jlo Jhi) ×ˢ Icc 0 (c + σ)) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ContDiffOn ℝ 4 (bulkWeberY F μ X) (Icc 0 (c + σ))) ∧
      (∀ k ≤ 4, ContinuousOn (fun q : (Par × ℝ) × ℝ =>
        iteratedDerivWithin k (bulkWeberY F q.1.1 q.1.2) (Icc 0 (c + σ)) q.2)
        ((K ×ˢ Icc Jlo Jhi) ×ˢ Icc 0 (c + σ))) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ k ≤ 4, ∀ u ∈ Icc 0 (c + σ),
        |iteratedDerivWithin k (bulkWeberY F μ X) (Icc 0 (c + σ)) u| ≤ M_Y) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi,
        ContDiffOn ℝ 4 (bulkWeberYExt F μ X) (Icc (-((c + σ) / 16)) (c + σ)) ∧
        (∀ u ∈ Icc 0 (c + σ), bulkWeberYExt F μ X u = bulkWeberY F μ X u) ∧
        ∀ k ≤ 4, ∀ u ∈ Icc (-((c + σ) / 16)) (c + σ),
          |iteratedDerivWithin k (bulkWeberYExt F μ X) (Icc (-((c + σ) / 16)) (c + σ)) u| ≤ M_ext) := by
  have hreg4 : PrincipalReg F K 4 := principalReg_mono hreg (by norm_num)
  obtain ⟨cH, CY, M_Y0, hcH, _, hturn, hHz, hmF, hmO, hCY, hYc, hYcd, _⟩ :=
    exists_bulk_weber_coord hK hhyp hreg4 hband hgeom hoverlap
  set P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi with hP
  set T : ℝ := c + σ with hT
  have hTpos : 0 < T := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hP_comp : IsCompact P := hK.prod isCompact_Icc
  have hreg2 : PrincipalReg F K 2 := principalReg_mono hreg (by norm_num)
  have hum_c : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) P :=
    bulk_uMinus_continuousOn hhyp hreg2 hband hgeom hoverlap
  -- the jets of order `4`
  have hJet : JetFam P (Icc 0 T) 4 (fun p u => bulkWeberY F p.1 p.2 u) := by
    rcases P.eq_empty_or_nonempty with hP_emp | hP_ne
    · exact jetFam_global_of_local fun p0 hp0 => absurd hp0 (by simp [hP_emp])
    obtain ⟨x0, cH1, M_ρ, M_y, M_q1, M_q, η, hx0_pos, hx0_lt, hcH1, _, hMy_nn, _, hMq_nn,
      hdom_in, hρ_le, hη_le, hq1_le, hMq_bd, hH_η, hH_q, hsol, hη0, hη_c⟩ :=
      bulk_turn_local_eta_exists hK hhyp hreg4 hband hgeom hoverlap hP_ne
    obtain ⟨M_turn, hMturn_nn, hη_cd3, hη_bd3⟩ :=
      bulk_turn_local_eta_c3 hhyp hreg4 hgeom hx0_pos hcH1 hMy_nn hMq_nn
        hdom_in hρ_le hη_le hq1_le hMq_bd hH_η hH_q hsol hη_c
    have hglue : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), |u - F.uMinus μ X| < x0 →
        bulkWeberY F μ X u = 2 * bulkRho F μ X + (u - F.uMinus μ X) * η (μ, X) (u - F.uMinus μ X) :=
      fun μ hμ X hX u hu hux =>
        bulk_turn_local_glue hK hhyp hreg4 hband hgeom hoverlap hμ hX hx0_pos hcH1
          (hdom_in (μ, X) ⟨hμ, hX⟩) ((hη_cd3 (μ, X) ⟨hμ, hX⟩).of_le (by decide))
          (hH_η (μ, X) ⟨hμ, hX⟩) (hH_q (μ, X) ⟨hμ, hX⟩) (hsol (μ, X) ⟨hμ, hX⟩) hu hux
    have hη_cIoo : ContinuousOn (fun q : (Par × ℝ) × ℝ => η q.1 q.2) (P ×ˢ Ioo (-x0) x0) :=
      hη_c.mono (Set.prod_mono_right Ioo_subset_Icc_self)
    have hosc := bulk_osc_jets hhyp hreg4 hband hgeom hoverlap hcH hturn hHz hYc hYcd
    have hforb := bulk_forb_jets hK hhyp hreg4 hband hgeom hoverlap hx0_pos hglue hη_cIoo hYc hYcd
    have hturnj := bulk_turn_jets hK hhyp hreg hband hgeom hoverlap hx0_pos hx0_lt hcH1 hH_η hH_q hsol
      hη_c hη_cd3 hglue
    refine jetFam_global_of_local fun p0 hp0 u0 hu0 => ?_
    rcases lt_or_ge (F.uMinus p0.1 p0.2) u0 with hlt | hge
    · exact hosc p0 hp0 u0 hu0 hlt
    rcases lt_or_ge u0 (F.uMinus p0.1 p0.2 - x0 / 2) with hlt2 | hge2
    · exact hforb p0 hp0 u0 hu0 hlt2
    · refine hturnj p0 hp0 u0 hu0 (abs_lt.mpr ⟨by linarith, by linarith⟩)
  -- derivatives: continuity and uniform bounds
  have hDc : ∀ k ≤ 4, ContinuousOn (fun q : (Par × ℝ) × ℝ =>
      iteratedDerivWithin k (bulkWeberY F q.1.1 q.1.2) (Icc 0 T) q.2) (P ×ˢ Icc 0 T) :=
    fun k hk => hJet.2 k hk
  obtain ⟨C, hC⟩ := (hP_comp.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun q : (Par × ℝ) × ℝ => ∑ k ∈ Finset.range 5, |iteratedDerivWithin k (bulkWeberY F q.1.1 q.1.2) (Icc 0 T) q.2|)
    (continuousOn_finsetSum _ fun k hk => (hDc k (by simpa [Nat.lt_succ_iff] using hk)).abs)
  set M_Y : ℝ := max C 0 with hMY
  have hbd : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ k ≤ 4, ∀ u ∈ Icc 0 T,
      |iteratedDerivWithin k (bulkWeberY F μ X) (Icc 0 T) u| ≤ M_Y := by
    intro μ hμ X hX k hk u hu
    have h1 := hC ((μ, X), u) ⟨⟨hμ, hX⟩, hu⟩
    have h2 : |iteratedDerivWithin k (bulkWeberY F μ X) (Icc 0 T) u| ≤
        ∑ j ∈ Finset.range 5, |iteratedDerivWithin j (bulkWeberY F μ X) (Icc 0 T) u| :=
      Finset.single_le_sum (f := fun j => |iteratedDerivWithin j (bulkWeberY F μ X) (Icc 0 T) u|)
        (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
    exact h2.trans ((le_abs_self _).trans (h1.trans' le_rfl)) |>.trans (le_max_left _ _)
  have hext := fun μ (hμ : μ ∈ K) X (hX : X ∈ Icc Jlo Jhi) =>
    hestenes4_c4_bound hTpos (hJet.1 (μ, X) ⟨hμ, hX⟩) (hbd μ hμ X hX)
  refine ⟨cH, CY, M_Y, 20 * 16 ^ 4 * M_Y, hcH, le_max_right _ _, by positivity, hturn, hHz, hmF, hmO, hCY, hYc,
    fun μ hμ X hX => hJet.1 (μ, X) ⟨hμ, hX⟩, hDc, hbd, fun μ hμ X hX => ?_⟩
  exact hext μ hμ X hX

end Assembly

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_bulk_weber_coord_C4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_bulk_weber_coord_C4

end FormalResearch.JacobiEigenvectors.Charts
