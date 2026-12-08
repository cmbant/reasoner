module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkTurn
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkOsc
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkForb

/-!
# Paper J, WP3b: global bulk Weber–Langer coordinate `Y(u; X)` through the hard-edge collision

Assembles the global bulk Weber–Langer coordinate `Y(u; X)` (`bulkWeberY`) and turning-point
factor `H_Z(u; X)` (`bulkWeberHz`) on `[0, c + σ]` for `(μ, X) ∈ K × [Jlo, Jhi]`, allowing the
hard-edge collision `X = B_0(0)` (`u_- = 0`) inside `[Jlo, Jhi]`.

The oscillatory and forbidden away-from-turn parts are in `WeberCoordBulkOsc.lean` (which defines
`bulkWeberHz`) and `WeberCoordBulkForb.lean`, both imported here. Headline theorem:
`exists_bulk_weber_coord`, discharging the coordinate fields of `BulkWeberCore`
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
