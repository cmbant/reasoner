# FIVE-W design: the general-weight five-term expansion in Lean

This note is rewritten, not appended to, as packages land. Git holds the history, including the original agy plan
(2026-12-03) and its three external reviews.

## 0. Target

Paper II, `CFT/modular_bootstrap/paper/constant_term_universality.tex`, Theorem `ctu:main`, eq. `ctu:five`. For
`(w,Q)` satisfying `(H_w)` (`FixedWeightProblem`, integer `w ≥ 1`, `p = w - 1`, `Q = ∏ (1 - q^{μ_ℓ})`, `μ_ℓ > 0`), in
Lean's variable `c` (the paper's `c̃ = c - c_vac`), there are `c_0, C_-, C_+` such that for `c ≥ c_0`

```
P5(c) - C_- c^{-1} ≤ prob.Delta_best c ≤ P5(c) + C_+ c^{-1} log c,
P5(c) = c/lambdaV + Aopt c^{1/3} + c0 + c1Langer c^{-1/3} + d2Of c0 γ0 c^{-2/3},
c0 = alphaTip g1 (ctu:consts),  γ0 = gamma0Of g1 g3,  g1 = g1OutWA, g3 = g3OutWA (ctu:g13).
```

Companions: `ctu:O1` (corollary: bounded remainder and the constant term `c0` to `O(c^{-1/3})`), `ctu:table`
(closed forms at `μ = 1/2, 1, 2, 3` and the five families), and the `c`-centred form (`B_0^* = c_0^* - c_vac/Λ_V`,
`d_{2,c}^* = d_2^* - (c_vac/3) A_opt`).

## 1. Status (reasoner `master`, 2026-12-05)

**Lower half: DONE.** `LowerCombinedAssembly.generalWeight_ctu_five_lower prob` is the left inequality of `ctu:five`
for every `FixedWeightProblem`, with no sign hypothesis on `c_0^*` (checked at `w = 2, Q = 1`, where `c_0^* > 0`,
`GeneralWeight/SignFreeLowerCheck`). FIVE-L was generalised in place, and every Virasoro declaration was re-derived
under its old name.

**Wiring into consumers: DONE.** `ctu:O1` identifies `T_V - T_* → c_0^*(w,Q)` (`SingleLevelC0Star.T_V_sub_TStar_tendsto`); this gives
`sr:single-level` / `dsl:d1-asym` with `b = c_0^*` (`one_level_d1_asym_c0`, `one_level_near_opt_mass_c0`) and its integer-spectrum form
(`IntMainFiveTerm.int_optimiser_first_cluster_c0`); `IntMainFiveTerm.int_main_five_term` is the five-term corollary of `int:main`;
`pmix:main` liminf (`Mixtures/PmixMain.pmix_main_1_liminf`) is unconditional through `GeneralWeight.pmix_liminf_unconditional`, which does not use the upper half.

**Upper half: DONE** (U12, `five_term_upper_gw_uncond`, `ctu_main_gw_uncond`). FIVE-U was generalised in place over the datum stack
`OuterStripDatum ⊂ OuterTipDatum ⊂ UpperDatum`. The general-weight instances are `gwOuterStripDatum`
(`OuterStripGW`), `gwOuterTipDatum` (`OuterTipGW`) and `gwUpperDatum prob` (`UpperDatumGW`). The Virasoro instances
are `virasoro*Datum`. For each contract `X` there is an `XOf D`, Virasoro is re-derived as
`XOf virasoroUpperDatum`, and `gw_x` proves `XOf (gwUpperDatum prob)`.

| contract | general-weight proof | file |
|---|---|---|
| outer strip `S1`-`S4`, strip envelope | `gw_outer_strip_contracts`, `OuterS3GW` | `OuterStripGW`, `OuterS3GW` |
| E0, E0ii | `gw_e0`, `gw_e0ii` | `OuterTipGW` |
| E1, E2 | `gw_e1`, `gw_e2` | `UpperDatumGW` |
| E3 | `gw_e3` | `UpperE3GW` |
| E4, A1, A2 | `gw_e4`, `gw_a1`, `gw_a2` | `UpperE4A1A2GW` |
| E5, A3, E9 | `gw_e5`, `gw_membership`, `gw_e9_uncond` | `UpperE6GW`, `UpperE5A3E9GW`, `UpperE9GWUncond` |
| E6 | `gw_e6` | `UpperE6GW` |
| E8, E8vi, ECsubReg | `gw_e8`, `gw_e8vi`, `gw_ecsubreg` | `UpperE8GW` |
| E10 | `gw_e10` (with `gwTipThermalDatum`), `gw_Ggeo_eq_virasoro_slit` | `UpperE10GW` |
| E7 | `gw_e7 prob : E7Of (gwUpperDatum prob)`, from the unconditional `e7Of D : E7Of D` (`UpperE7Complete`, via `e7Of_of_tauCoreChartOf` and `tauCoreChart_of_kernel_contOf D tauChartKernel_regOf tauChartCont_regOf`); bridge `e7_of_virasoro` (`UpperE7Of`) | `UpperE7GW`, `UpperE7Complete` |
| A4 (top, `c13_regionI` with `nmin`) | `gw_a4 prob : A4ConclNOf (gwUpperDatum prob)`, from the unconditional `UpperFinalA4.a4NOf D` | `UpperA4GW`, `UpperFinalA4` |
| ETauReg | `gw_etauReg` | `UpperTauRegGW` |
| A5 Cardy/density objects (U11-B0) | `gw_thermalMatches` and the `gw_*` instances | `UpperA5CoreGW` |
| A5 top (U11-B5), two-sided `ctu:main` (U12) | `gw_c14_window`, `gw_c14_vacuum`; `five_term_upper_gw_uncond`, `ctu_main_gw_uncond` | `UpperA5WindowGW`, `UpperGWUncond` |
| E4b, E4bLobe, E4cAll | weight-free; `e4b`, `e4bLobe`, `UpperE4cAll.e4cAll` used as they are | |

**Remaining:** only the optional `c`-centred form of U13 (the companions `ctu:O1`, `ctu:table` are done). The general-weight upper headline and the two-sided `ctu:main` are unconditional (`five_term_upper_gw_uncond`, `ctu_main_gw_uncond`, U12), and the retirement of the Virasoro duplicates (U9-B5, U10-B5, U11-B5) is finished; the Virasoro A5 window chain is kept on purpose (U11-B5). The 2026-12-04 survey of the Lean below found **no hidden Virasoro-only hypothesis** in E7, A4 or
A5: no sign of `c_1(δ)` or `c_0^*`, no `p = 0` integrability, no `e^{-πx}` outer rate. Every `e^{-π|x-y|}` in E7 is
Blaschke-pair geometry and weight-free. The genuinely weight-dependent content is small: E7 has 3 files, A4 none,
and A5's weight dependence is carried by the invariance identities proved in U11-B0.

## 2. Packages

Sizes are measured line counts of the files touched. "Mechanical" means threading `D` (and `T`) through definitions
and replacing each Virasoro object by its existing `…Of` form. "New" means a statement with no Virasoro counterpart
to copy.

**Cross-cutting decisions (settled):**
- **`T : TipThermalDatum D.toOuterTipDatum` is an argument, not an `UpperDatum` field.** `E10Of D T` already takes it
  this way. `UpperE10Envelope`, where the structure lives, imports `UpperE7Fexact`, so a field would create an import
  cycle once E7 is over `UpperDatum`. The instances are `virasoroTipThermalDatum` and `gwTipThermalDatum prob`
  (`UpperE10GW`). The proofs in E7, A5 and the assembly take `(D, T)`; the **statement `E7Of D` takes no `T`**.
  A5 also needs `ThermalMatches D T` (`T.thermReal = tipThermalOf D` on `x > 0`; `gw_thermalMatches`, and at
  Virasoro); the assembly carries it as a hypothesis on the pair, so `T` stays an argument.
- **`ETauRegOf D` and `etauRegOf_of_E1Of`** (`UpperTauRegOf`; the core `etauRegFor_of_split` is in `UpperTauReg`) are done (U9-B0), with `gw_etauReg prob`
  (`UpperTauRegGW`). They are needed by A4 (Cell1Shell, LowCore, MidFinal) and A5 (Hat side).
- **Coupling (resolved in U10-B5).** `UpperE7Main` (removed in U9-B5) imported `UpperA4Final` and called `a4_of_e7`. The Virasoro
  headline `UpperE7.a4` now lives in `UpperFinalA4` (it needs `UpperA4MidCoreOf`, which imports `UpperE7Complete` for `e7Of`, so it
  cannot stay there); `UpperA4Final` is deleted.

### U9: E7 (`UpperE7*`, 167 files, 32.1k lines; Lemma C13 shifted Langer and `ctu:tip-kernel`)

The top statement is `UpperE7Complete.e7 : E7 := e7_of_virasoro (e7Of virasoroUpperDatum)` (`e7Of D` is the datum form, with
`tauChartCont_regOf` in place of the retired Virasoro `tauChartCont_reg`, which is not restored). The `E7` statement
(`UpperEstimates.lean` ~378) reads only `uProf`, `Wtip`, `Fexact`, `sigmaHat`, `xsplit`, and each has an `…Of`.
The contracts E7 consumes (`e0`, `e1`, `e8_final`) all have proved `…Of` forms. E2, E4 and E6 enter only through
lemmas that already have `Of` versions.

- **New content (3 files, 469 lines, plus 2 datum fields).**
  - `Lobe` needs the lobe modulus identity `‖ℰ_δ(x)‖ e^{Re ΔΦ} = ‖F_δ(ζ_D(x))‖` for `|x| < ξ_*`. **Done (U9-B0):**
    `UpperDatum` field `hEeExt_modulus_lobe` (Virasoro: `UpperE7.EeExt_modulus_identity_lobe`; general weight:
    `gwEeExt_modulus_identity_lobe`, sharing `gwEeExt_modulus_of_tendsto` with the slit identity). Over `D`,
    `UpperE7Pot.EeExt_modulus_allOf D` combines both fields (`x > 0`).
  - `Fexact` needs continuity of `fDelta D.Gout δ` on `closure halfDisc \ singPts`. **Done (U9-B0):** field `hfDelta_cont`.
    `UpperE7Fexact` is over `D`: `continuousOn_fnormOf`, `fnorm_posOf`, `fexactOf_window D (he0 : E0Of …)`, the Virasoro forms being
    instances of `fexact_window_of_ext`; `FexactOf` moved to `UpperFexactOf` (below `UpperE7Fexact`) and
    `psiDeltaOf_near_zero` is in `UpperE7ChartPsi`.
  - `LogFexact` replaces `tipThermalReal`/`tipEnvelope` by `T.thermReal`/`tipEnvelopeOf D T`.
- **Mechanical with datum fields (about 10 files, 1.3k lines).**
  - Pot: `thetaPot_unified` becomes `thetaPotOf_eq`, via `two_deriv_McOf` and `re_DeltaPhiOf_real`.
  - Chart, Pair: `h0Vir` becomes `h0Of`.
  - Split, Window, Unif5: `EeExt` lemmas become the datum fields `hEeExt_real`, `hEeExt_diff`, `hEeExt_modulus`.
  - PieceTau: `DeltaPhi`.
  - ChartPsi, ChartD2-D4: `e0` becomes `e0Of`. `psiDeltaOf_d2` already exists in `UpperE10TipWin` and must not be
    duplicated.
- **Purely mechanical:** the rest. About 32 files (6.3k lines; the TauChart contour geometry, K3, XiCancel and
  similar) contain no datum object at all.
- **Signs.** E7 already inverts `M_c` only at quantiles `≥ 1` and handles the first cell with the signed density
  `∫|2M_c'| ≤ C a` (`tip_basic`, PieceL2 167-231), so `tip_basicOf` covers it. The design's earlier suspicion about
  the `(1+|Re b|)^{-p}` power in `Esm6` is moot: `Esm6` is a real `C¹` window remainder.
- **Batches.** Sequential, each exporting `fooOf D …` plus the Virasoro wrapper:
  - **B0** (done, U9-B0), datum: the two fields in `UpperDatum`/`UpperDatumGW`, proved for both instances; `ETauRegOf`;
    the frozen `E7Of D` with `e7_of_virasoro` (`UpperE7Of`).
  - **B1** (done, U9-B1), profile/window core (23 files, 3.2k lines): every file now exports its `…Of D` statements; the
    Virasoro statements are unchanged. Routes used (all with `D : UpperDatum`, objects via `D.toOuterTipDatum`):
    *abstract-in-the-data* (one proof, both instances) for `Shell` (`E7BodyG`, `e7BodyG_of_log_ratio`), `ChartD2-D4`
    (`psi_d2_of_ext`, `psi_d3_of_ext`, `psi_smooth_of_ext`; `psiDeltaOf_d2` moved here from `UpperE10TipWin`, which now aliases it),
    `Wred`/`SplitWin` (`wRealG`, `SredG`, `wTailG`, `wPairG`, `tail_numer_posG`, `sred_specG`, `sred_splitG` over the sites/widths
    `(uS, eS)`); *wrapper through the tip-window comparison* `virasoro_tip_window_eq` (now in `ChartPsi`; Virasoro `τ̂`,
    `F_even^exact` agree with the `virasoroOuterTipDatum` ones on `x > ξ_* - ρ`) for `tauHat_deriv_quarter`, `sigmaHat_window`,
    `logFexact_c1`; *Of copy of the proof* for the objects that differ from the Virasoro ones only through the lobe or through
    hypotheses (`hsh`, `hct`): `Chart`, `Pair`, `Pot`, `Sites`, `Tred`, `WredA`, `Window`, `Split`, `SplitFinal`. Weight-free and
    untouched: `ChartDslopeJoint`, `DslopeC1`, `Lobe`, `Tip`, `WredB`, `Fexact` (B0). Only `LogFexact` needs `T`
    (`logFexactOf_c1 D T`, with `therm_contDiffAtOf`: `T.thermReal` is `C¹` near `ξ_*` from `hAnalytic` and `hTrace`).
    **Exported interface for B2a-B4** (`UpperE7` namespace unless noted):
    - statement pieces: `E7BodyG`/`E7BodyOf D`/`e7Of_iff`/`e7BodyOf_of_log_ratio` (Shell, `UpperE7Of`: the one reduction to a
      single continuous `E`), `prefE7Of`, `numE7Of`, `denE7Of`, `EwinOf` (Window), `firstFacOf` (Chart), `TredOf` (Tred),
      `wRealOf`, `SredOf` (Wred), `wTailOf`, `wPairOf` (SplitWin), `pairProdROf` (Pair), `pairQOf`, `pairTailOf` (Split),
      `lobeTermOf` (Split), `sHatOf`, `epsHatOf`, `XiPairOf`, `EsmKOf` (SplitFinal);
    - window identity: `e7Of_E_window D P hν` (hypotheses `∀ k ≥ 2, 0 < epsPrimeOf D P c k` and `≤ 1/8`, as `E1Of` gives them),
      `ewin_potentialOf`, `ewin_splitOf`, `uProfOf_potential_all`, `thetaPotOf_unified`;
    - specs: `sigmaHatOf_window`, `sigmaHatOf_strictMonoOn`, `tredOf_spec`, `sred_specOf`, `tail_numer_posOf`, `epsUOf_pos`,
      `uSiteOf_eq_chart`, `u1Of_eq_chart`, `pairProdROf_pos`, `BD_realOf`, `epsPrimeOf_pos`, `pairProdROf_split`,
      `log_pairProdROf_split`, `sred_splitOf`, `tauHatOf_deriv_quarter`, `psiDeltaOf_near_zero`, `psiDeltaOf_d2`, `psiDeltaOf_d3`,
      `psiDeltaOf_smooth` (E0Of is `UpperE0.e0Of D`, unconditional, called inside), `logFexactOf_c1`.
    The Virasoro twins of these statements are retired (U9-B5, below).
  - **B2a** (done, U9-B2a), detuning (41 files, 7.2k lines): 33 files gained an `Of` section, 8 are weight-free and untouched
    (AiryGeom, C1Ext, DeltaDeriv, Dense, IntMajorant, NearCover, UnpairedArith, XiCancel: no datum object). Route: *Of copy of the proof*
    appended in the same file (as in B1 `Sites`/`Window`), generated mechanically from the Virasoro text and compiled unchanged except
    for a `nlinarith only` in `DriftRem`. A statement is a copy only for the datum objects: `tauHat`, `sigmaHat`, `chiTilde`, `psiDelta`
    become the `…Of D.toOuterTipDatum` objects, `epsPrime`, `Wtip`, `XiDet`, `dHat`, `epsTil`, `epsHat`, `sHat`, `coshm1`, `eta`,
    `uSite`, `epsU` the `…Of D` ones; lemmas that need only the tip objects take `D : OuterTipDatum` (`tauHat_lipOf`,
    `tauHat_lip2Of`, `tauHat_deriv_upperOf`, `tauHat_*_unifOf`, `chiTilde_gapOf`, `gamma_winOf`, ...), the rest `D : UpperDatum`.
    The Virasoro statements are untouched. Naming: the copy of `foo` is `fooOf` (suffix, not infix), all in `UpperE7`.
    **Exported interface for B2b-B4:**
    - objects (`UpperE7`, over `D : UpperDatum`): `epsTilOf`, `dHatOf`, `dLanOf`, `XiDetOf`, `GPairOf`, `driftTermOf`, `driftRemOf` (PairGlue);
    - window chart: `tauHat_lipOf`, `tauHat_lip2Of`, `tauHat_deriv_upperOf`, `tauHat_sub_geOf`, `tauHat_deriv_leOf`, `sigmaHat_bilipOf`,
      `tauHat_xiStar_leOf`, `airyArg_xiStar_leOf`, `tauHat_deriv_quarter_unifOf`, `tauHat_lip_unifOf`, `tauHat_lip2_unifOf`,
      `sigmaHat_window_unifOf`, `sigmaHat_c1_windowOf`, `sigmaHat_c1_window_unifOf`, `gamma_winOf`, `gam_eqOf`;
    - sites: `chiTilde_deriv_boundOf`, `chiTilde_incrOf`, `chiTilde_deriv_two_sidedOf`, `chiTilde_gapOf`, `gamma_sitesOf`,
      `chiTilde_cell_widthOf`, `sigmaHat_le_iffOf`;
    - detuning: `xiPair_eq_detOf`, `ewin_split_detOf`, `xiDet_nearOf`, `xiDet_farOf`, `xiDet_near_winOf`, `xiDet_far_geOf`,
      `xiDet_site_leOf`, `xiDet_hasDerivAtOf`, `xiDet_deriv_boundOf`, `xiDet_deriv_envelopeOf`, `xiDet_driftOf`, `xiDet_drift_winOf`,
      `xiDet_mvt_farOf`, `xiDet_centralOf`, `xiDet_pair_sumOf`, `xiDet_pair_sum_wOf`, `driftRem_leOf`, `driftRem_sumOf`,
      `xiDet_site_dataOf`, `xiDet_far_tailOf`, `xiDet_far_tail_leftOf`, `xiDet_unpairedOf`, `xiDet_unpaired_refOf`,
      `xiDet_xiStar_sumOf`, `xiDet_xiStar_sum2NOf`, `xiDet_xiStar_siteOf`, `xiDet_xiStar_sum_MOf`, `xiDet_xiStar_instOf`;
    - integrability: `continuous_WtipOf`, `e7_hintOf`, `e7_hint_unifOf`, `wtip_env_realOf`, `wtip_env_lobeOf`, `wtip_pt_realOf`,
      `wtip_near_siteOf`, `e7_interpOf`.
    The Virasoro declarations these copies were made from are retired (U9-B5, below).
  - **B2b** (done, U9-B2b), cells and E7 assembly (28 files, 7.6k lines, all gained an `Of` section; 2.9k lines added): Assembly, Below, BodyEsm,
    Cell*, Diff*, EsmWin, Final, Hb3, Near{Env,Int,Pt,SiteB,W}, PointSum, S1Bound, SigmaCell, Unif2-Unif7. Route: *Of copy of the proof*
    appended in the same file, generated from the Virasoro text exactly as in B2a (no Virasoro statement touched). Two exceptions: (a) `Unif5`:
    the uniform radius `fexact_window_unif` is now an instance of the new abstract `fexact_window_unif_of_ext` (as `fexact_window` is of
    `fexact_window_of_ext`), and `fexact_window_unifOf D` is the other instance, so that Virasoro proof is not duplicated (`fexact_window_of_ext`
    itself could be re-derived from the uniform one, but after U9-B5 only the dead `fexactOf_window` uses it); `e7_E_window_unifOf` is the `e7Of_E_window` proof with the uniform radii;
    (b) `NearInt`: `windowCellOf D` (the `UpperA4Cell.window_cell` argument with `σ̂^{(D)}`, `x_split^{(D)}`) is a local copy of the U10-B1
    `UpperA4Cell.window_cellOf` (dedupe at integration). `Assembly` now imports `UpperE7Of` (for `E7BodyOf`).
    **Exported interface for B3-B4** (`UpperE7` namespace, over `D : UpperDatum` unless noted):
    - `HeightHypsOf D P Ce c` (CellTotal), `Esm2Of D`, `Bad7Of (D : OuterTipDatum)` (Assembly), `Esm6Of D`, `Esm2WinOf D` (BodyEsm, EsmWin);
    - cells and sites: `xiDet_gap_absOf`, `xiDet_cell_pairOf`, `xiDet_cell_pair_refOf`, `xiDet_cell_sumTOf`, `xiDet_central_cellOf`,
      `xiDet_cell_lowOf`, `xiDet_cell_highOf`, `xiDet_cell_totalOf`, `xiDet_sum_belowOf`, `xiDet_sum_windowOf`, `xiDet_diff_cellOf`,
      `xiDet_diff_sigmaOf`, `xiDet_diff_lobeOf`, `nearSite_intOf`, `nearSite_B_boundOf`, `wtip_cell_boundOf`, `windowCellOf`;
    - assembly: `e7_assemblyOf` (Ξ-identity and the three pointwise clauses), `e7Body_of_splitOf`, `e7_hb3Of` (the `W|Ξ - Ξ(ξ_*)|` integral),
      `e7Body_of_esmOf`, `esm6_of_winOf`, `e7Body_of_winOf`, uniform forms `e7_assembly_unifOf`, `e7_hb3_unifOf`, `e7Body_of_esm_unifOf`,
      `e7_E_window_unifOf`, `fexact_window_unifOf`, and the top `e7Of_of_esm6 D ρ₂ hρ₂ hS` / **`e7Of_of_win D ρ₂ hρ₂ hS : E7Of D`** with
      `hS : ∃ νS > 0, ∃ KmS, ∀ P, P.ν0 ≤ νS → KmS P.ν0 ≤ P.Kδ → 2 Cbuf + 8 ≤ CI → ∀ Ce, ∀ Cs ≥ 0, Esm2WinOf D ρ₂ P Ce Cs`. No tip thermal
      datum `T` and no `ECsubReg` enter: `e1Of D`, `site_data3Of D`, `e8Of D` are called inside. So `E7Of D` reduces to the window statement `Esm2WinOf`,
      which B3 (`UpperE7Pieces`, `Esm2Reg`) proves from the pieces and B4 (the tip-kernel chart) feeds.
    The Virasoro declarations these copies were made from are retired (U9-B5, below).
  - **B3** (done, U9-B3), pieces and τ-tail (34 files, 6.7k lines; 26 files gained an `Of` section, 3.8k lines added): EsmReg, Pieces, PieceDefs,
    PieceFK{L,Taylor,Bound,Deriv,Reg}, PieceMom{A,B}, PieceDecomp, PieceSites, PieceGeo, PieceL2, PieceTail, PieceTau, GPairExt, TailSpec,
    TauCoreChart, TauTail{Cells,Cov,Eps,Id,Sum,Core,Reg}. **Eight files are datum-free and untouched:** AiryC1, LangerJoint, TailCauchy, TailSum,
    TauCoreAiry, TauTailDeriv, TauTailDetune, TauTailKernel (`airy_tail_cauchy`, `airy_tail_spec`, `tail_factor_k`, `airyTail_real_c1`,
    `airy_FG_value` and the Airy/Langer calculus are stated for site and width sequences `u e`, so they serve every datum). Route: *Of copy of the
    proof* appended in the same file, as in B2 (no Virasoro statement touched); the generator needed hand patches only for names whose `Of` form
    sits in another namespace (`UpperE2.chiShOf_strictMonoOn`, `UpperE2.chiShOf_tendsto_atTop`, `UpperE2.chiTildeOf_eq_chiShOf`,
    `UpperE5.summable_exp_neg_pi_chiTildeOf`, which gave `TauTailSum` an import of `UpperE5Strip`) and for `D.DeltaPhi` in `tau_potential_closedOf`.
    One heartbeat raise: `set_option maxHeartbeats 800000` over the `Of` section of `TauTailCov`.
    **Exported interface for B4** (`UpperE7`, over `D : UpperDatum`, or `D : OuterTipDatum` where the Virasoro lemma needs only the tip objects):
    - pieces: `PieceRegOf D ρ₂ P Ce Cs F`, `pieceReg_addOf`, `esm2Reg_of_piecesOf`, `Esm2RegOf`, `esm2Win_of_regOf`; `pieceFKOf`, `pieceFTauOf`,
      `pieceFTailOf`, `pieceTauTailOf`, `pieceTauCoreOf`, `pieceSplitOf`, `pieceYcOf`, `pieceThetaKOf`, `airyCoreEOf`;
    - Euler-Maclaurin core: `pieceLOf`, `pieceL_boundOf`, `pieceL_hasDerivAtOf`, `pieceL_decompOf`, `pieceL_tauOf`, `pieceL_linOf`, `pieceL_taylorOf`,
      `Mc_pieceYcOf`, `mass_pieceYcOf`, `pieceFK_eq_pieceLOf`, `piece_sitesOf`, `tip_linear_moment_extOf`, `tilde_site_defectOf`,
      `PieceL2BoundOf`, `pieceL2BoundOf`, `pieceReg_FK_unconditionalOf D`;
    - window geometry: `WindowGeoOf`, `window_geoOf`, `window_geo_unifOf`, `chart_xsplitOf`, `bad7_window_finiteOf`;
    - chart extension: `GPairExtOf`, `gpair_eq_extOf`, `gpairExt_c1Of`, `tauHat_d2Of`; tau potential: `tau_potential_closedOf`;
    - τ-tail: `tail_cellsOf`, `pieceTauTail_hasSumOf`, `tauTail_coreOf`, `tauTailRegOf D : TauTailRegOf D`; tail: `pieceReg_tailOf D`;
    - top: `pieceReg_tauOf D hT hC`, `pieceReg_airyCoreOf D`, `tauCoreReg_of_chartOf D`, `UpperE7MainOf.e7Of_of_tauCoreOf D (hC : TauCoreRegOf D) : E7Of D`.
    **Interface B3 to B4 (one hypothesis).** B3 proves `E7Of D` from the chart comparison alone:
    `theorem e7Of_of_tauCoreChartOf (D : UpperDatum) (h : TauCoreChartOf D) : E7Of D` (`UpperE7MainOf`), where
    `def TauCoreChartOf (D : UpperDatum) : Prop := ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (fun c d x => pieceTauCoreOf D P c d x - airyCoreEOf D.toOuterTipDatum P c d x)`
    (`UpperE7TauCoreChart`). B4 proves `TauCoreChartOf D` (Virasoro: `tauCoreChart_of_kernel_cont tauChartKernel_reg tauChartCont_reg`, so
    `TauChartKernelOf D` and `TauChartContOf D` are the two B4 statements, both proved).
  - **B4** (done, U9-B4), tip-kernel chart and top (41 files, 7.4k lines; 22 TauChart files gained an `Of` section, 2.7k lines added; `UpperE7Complete` edited, `UpperE7GW` new):
    **Sixteen TauChart files are datum-free and untouched** (pure chart/Airy/contour calculus: Arc, BottomMajorant, Boundary, ContCut, ContRegular, Contour, CutSep,
    K3Bound, K3Hadamard, K3Log, K3MixedAlg, Phase, Ratio, Rectangle, RectangleGeometry, SideReg). The other 22 (Decomp, Congr, First, Kernel, K1, K2, K3Jet, K3Bound2, K3Mixed,
    K4Cut, K4Reg, NodeLoc, Subtractions, ContReal, ContSubst, ContTrace, ContGlue, Hol, PieceReg, Window, ContProof, Assembly) use the *Of copy of the proof* route
    (generator `cv.py`; objects over `D : OuterTipDatum` where only tip objects occur, `D : UpperDatum` where `PieceRegOf` occurs; no abstract core was needed because the
    chart kernel, `tauChartCont` and the sites already sit over `tauHatOf`/`McOf`/`chiTildeOf`). Hand patches: `D` as a local name (`K3Jet`), `thetaPot_eq_integral`
    to `unfold thetaPotOf` (`ContReal`), a rewrite list continued on a second line (`ContSubst`), `UpperE0.e0Of D` (`Hol`), `nodeLocAllOf D.toOuterTipDatum`
    (`NodeLoc`). No heartbeat raise. **No datum field was missing.**
    Exported: `tauChartKernel_regOf D : TauChartKernelOf D` (`NodeLoc`), `tauChartCont_regOf D : TauChartContOf D` (`ContProof`),
    `tauCoreChart_of_kernel_contOf D` (`Assembly`), and in `UpperE7Complete`: `e7Of D : E7Of D` (unconditional for every `D : UpperDatum`); the Virasoro `e7` is now
    `e7_of_virasoro (e7Of virasoroUpperDatum)` and the Virasoro `a4` is `UpperFinalA4.a4`. `UpperE7GW.gw_e7 prob : E7Of (gwUpperDatum prob)`, with the
    concrete checks `probW2Q1_e7`, `probFracMu_e7` (no `T` is needed).
    The Virasoro chain (`e7_of_cont`, `e7_of_kernel_cont`, `tauChartKernel_reg`, `tauChartCont_reg`, `tauCoreChart_of_kernel_cont`, ...) is retired (U9-B5, below).
- **B5, retire the Virasoro E7 duplicates (done: U9-B5, then the E7 part of U10-B5).** U9-B5 (first sweep): the compiled
  environment of the 170 `UpperE7*` modules gave, for every declaration, the constants its type and proof use; roots were the
  declarations named outside `UpperE7*`, every `…Of` declaration and the statement files. 367 declarations (17.4k lines) were
  deleted, the B3/B4 Virasoro twins, the B2 twins and the datum-free helpers only they used; `UpperE7NearInt.windowCellOf` became
  `UpperA4Cell.window_cellOf`. U10-B5 (second sweep, after the A4 retirement, same method on the text reference graph with import-closure
  visibility; `UpperA4` and `UpperFinalA4` declarations were roots only where named as headlines): ten more Virasoro declarations that
  only A4 used were deleted: `tauHat_deriv_quarter`, `sigmaHat_window`, `sigmaHat_strictMonoOn`, `sigmaHat_window_unif`, `fnorm_pos`,
  `continuousOn_fnorm`, `E7Body`, `psiDelta_d2`, `em_cell_C1`, `em_sum_C1` (the `psiDelta_d2` and `sigmaHat_window_unif` mentions
  left in `UpperE10TipWin` and `FIVEW_DESIGN` notes are comments only).
  **Kept Virasoro E7 declarations (19), each used outside E7 by a live declaration** (A5 files, which are not edited in U10, `UpperE10*`,
  `UpperDatum*`, `UpperFinalUncond`, and the live A4 datum chain): headlines `e7` (`UpperE7Complete`), `gw_e7` (`UpperE7GW`);
  the Virasoro instances of generic cores that A5 uses (`langerTau_near_tip`, `virasoro_tip_window_eq`, `contDiffOn_dslope_joint`,
  `zetaD_ge`, `zetaD_le`, `continuous_Wtip`, `cauchyConst`, `psiDelta_smooth`, `sum_rpow_neg_third_le`, `lam_pos7`, `lam_pos'`,
  `hadInt_swap`, `continuousOn_derivD_xiStar`, `real_mem_diff`, `hev_zetaD_mem_diff`, `EeExt_modulus_identity_lobe`); `E7BodyG` (generic
  body used by the datum far/near cells). When A5 moves to the `…Of` forms at `virasoroUpperDatum`, these go too (U11).
  **Dead `…Of` declarations in E7: none.** Every E7 datum form is kept as the interface of U11.
  Stale text (not edited, outside the E7 and A4 sets): the `tauHat_lip2_unif` mention in the `UpperA5HatJets` docstring and the `uProf_potential_all` comment in `UpperDatum`.
- **Parallelism.** B3 is done, so the `Of` signatures of the 7 files B4 imports (GPairExt, PieceFKL, PieceGeo, PieceL2, TauCoreChart,
  TauTailCells, TauTailId) are on the branch. B4 imports them and proves `TauCoreChartOf D`.
- **The `E7Of D` statement is frozen** (`UpperE7Of`, U9-B0). It needs no `T`: the Virasoro objects `uProf`, `Wtip`,
  `Fexact`, `sigmaHat`, `xsplit` become `uProfOf D`, `WtipOf D`, `FexactOf D.toOuterTipDatum`, `sigmaHatOf …`, `xsplitOf …`.
  A4 and the A5 comb side are stated against `E7Of D`; B4's `gw_e7 prob : E7Of (gwUpperDatum prob)` takes `T` only in
  the proof (`e7Of D T`). The bridge is the one-way `e7_of_virasoro : E7Of virasoroUpperDatum → E7`.

### U10: A4 (`UpperA4*` 82 files, 15.3k lines, plus `UpperFinalA4`; Lemma C13 (3) Region I positivity)

The top statement is `UpperFinalA4.a4N (h7 : E7) : A4ConclN`, which is the `c13_regionI` field. E4 is discharged
inside A4 (use `e4Of`); E1 and E8 enter only through lemmas that already have `Of` forms. The weight enters A4 only
through `hhatProf`, which is consumed only through E4's Laplace-Airy representation. So there is **no new
`(w,Q)` mathematics**; the work needs only the `E7Of` statement, not its proof.

- **40 files (7.1k lines) are untouched:** pure Airy, comb and order algebra.
- **Two datum-level inputs found in batch 1 (lane `lane/fivew-a4b1`; Pref, PrefSharp, PrefLower, Neg, Cell done there):**
  - Window, Slope, Shell need general-`D` σ̂ window monotonicity: `…Of` forms of `sigmaHat_window`,
    `sigmaHat_strictMonoOn` (`UpperE7Tred`) and `tauHat_deriv_quarter` (`UpperE7ChartPsi`). They are on master (U9-B1), with no `E0Of` hypothesis (`UpperE0.e0Of` is unconditional).
  - CpreLower's datum input is DONE (`UpperE4SaddleLowerOf`): `B0ev_saddle_re_lowerOf D`, `cpre_lowerOf D`, and the
    stronger `B0ev_near_zero_re_lowerOf D` (both signs of `a`), from `hB0ev_eq` and joint continuity of the even part of
    `ampB0Of D` at `(0,0)`; Virasoro forms are one-liners. `B0ev_zero_zero_posOf` serves `cpre_upperOf` (dedupe with the
    lane's `B0ev_zero_zero_of` at integration). `UpperE4BC`'s inline `hB0_re_pos` (~52 lines) can become a call to it.
- **42 files (8.0k lines) are mechanical**, with three small new datum-level arguments:
  - `CpreLower` and `Neg` (`B0_zero_zero_pos`, `B0ev_eq_B0raw_saddle`): use `D.hB0ev_eq`,
    `ampB0Of_zero_zero_pos` (`UpperE4Amp` ~962) and continuity from `ampB0Of_smooth`, about 80 lines.
  - `PrefLower`: replace `fDelta_factor` by `fDelta G δ z = mEps δ z * fStar G z` (`UpperSmoothEnv`).
    `fDelta_hAdm`/`fDelta_zero` come from the `OuterDatum` argument or the new `hfDelta_cont` (U9-B0).
    `fnorm_pos` needs only `x ≥ ξ_*`, which `D.hEeExt_modulus` covers.
  - `Mid0.mid0_le_II` needs an `Of` copy (`coshm1Of_le_II`).
  - Keep the definitional shapes of `psiDeltaOf`, `fexact_eq`, `sigmaHat_sub` and the `qSub` denominator, since
    MidEta, MidBridge and MidCancel unfold them.
- **Batches:**
  - **B1** (18 files, 3.2k lines): Window, Slope, Shell, Cell, Pref, PrefSharp, PrefLower, Neg, CpreLower, Cell1,
    LowCmp, Cell1Shell, First, Wpt, Low, LowShell, LowCore, Core.
    **Status (lane a4b1, 2026-12-04):** done and built: `Pref`, `PrefSharp`, `PrefLower`, `Neg` (`cpre_upper_gen`, `cpre_upperOf` via `B0ev_zero_zero_posOf`; the lane's duplicate `B0ev_zero_zero_of` is removed), `Cell`, `First` (`wtip_first_pref_gen`/`_tail_gen`/`_ge_gen`, `wtip_first_geOf`, `e8cellFirstOf`), `Wpt` (`wtip_pt_factor_gen`, `wtip_pt_factorOf`), `Window` (`kappa_sigmaHatOf_chi1`, `v_ge_firstOf` over `OuterTipDatum`), `Slope` (`sigma_slopeOf`), `Shell` (`A4CoreOf`, `A4ConclOf`, `a4_regionI_of_coreOf`; Virasoro `a4_regionI_of_core` through `a4Core_vir`), and `CpreLower` (the Virasoro instance of `cpre_lowerOf` / `B0ev_saddle_re_lowerOf`, `UpperE4SaddleLowerOf`). `MidBridge` updated for `prefOf`. `Low` (`eta_lowOf`, `low_ptOf`, `low_floor_offOf`, `low_floorOf`, `wtip_re_continuousOf`), `LowShell` (`e8cellLowOf Dt`) and `Cell1` (`cell1_ptOf D`) are done and built. The cores `low_pt_gen`, `low_floor_off_gen`, `low_floor_gen`, `wtip_re_continuous_gen` and `cell1_core` are stated over window sequences `u`, `ev` with the tail hypothesis, or over reals, so each Virasoro declaration is an instance with no bridge (`WtipOf` agrees with `Wtip` only for large `c`, so a bridge would not give the unconditional Virasoro statement). `LowShell`'s Virasoro `e8cellLow` is re-derived by `wtipOf_virasoro_eventually`. The direct importers (`MidAux`, `MidNode`, `Cell8`, `LowCmp`, `MidFarPt`, `LowCore`) build. Then done and built (lane a4b1, 2026-12-04): `Cell1Shell` (`Cell1CoreOf D`, `cell1_coreOf D (h7 : UpperE7.E7Of D)`; `E4` is `e4Of D`), `LowCmp` (real-valued core `low_core_real`; `low_pt` and `low_ptOf D` are its instances), `LowCore` (`LowCoreOf D`, `low_coreOf D h7`), `Core` (`MidCoreOf D`, `a4CoreOf_of_parts`, `a4CoreOf_ofE7`, `a4_regionI_ofParts`). **Hypotheses of the datum result: `E7Of D` and `MidCoreOf D`** (the latter is B2). Everything else is unconditional on `D`: `e4Of`, `e1Of`, `e4b`, `e8cellFirstOf`, `e8cellLowOf`, `window_constOf`, `a4PrefLowerOf_thm`, `cpre_upperOf`, `chi1Of_spec`, `v_ge_firstOf`, `sigma_slopeOf`, `xsplit_ltOf`, `ewin_small`, `neg_bdd_pt`. The Virasoro `cell1_core`, `low_core`, `a4_core_of_parts` and `a4_regionI` keep their own proofs (Of-copy route, as B1 partly did): `E7 → E7Of virasoroUpperDatum` is not available (only `e7_of_virasoro` the other way), so they are retired in B5, not made instances now.
  - **B2** (19 files, 3.1k lines): Mid0, MidBk, MidBridge, MidCancel, MidEta, MidX, MidLin, MidMono, MidPts, MidData,
    MidBodies, MidNearW, MidCore, MidOv, MidAll, MidAux, MidShell, MidNode, Cell8.
    **Status (lane a4b1, 2026-12-04): all 19 files done (built with their direct importers).**
    Earlier (lane a4b1): `Mid0` (`mid0Of D`, with the conjunct `xiStar < chiTildeOf`, which lets `mid0_le_II` be an
    instance); `MidBk` (`coshm1Of_far_eq`); `MidCancel` (`csubOf_term_eq`); `MidBridge` (`sigmaHatOf_sub`, `prefA4Of_eq`,
    `prefA4Of_mul_upsilon`, `bridge_midOf`, `PrefA4_eq_Of`); `MidEta` (`eta_absOf`); `MidData` (`csub_lipOf D`); `MidX`
    (`sigma_two_pointOf`, `node_distOf`); `MidLin` (`mid_geoOf`, `x_linOf`); `MidMono` (`node_memOf`).
    This pass, each Virasoro statement kept and either an instance of a generic core or re-derived by transfer:
    - `MidPts`: `etaSharp_sq_le_of_coshm1II` (general site value and bound); `etaSharp_sq_le_eta_sq` an instance;
      `etaSharpOf_sq_le_etaOf D` (`UpperDatum`).
    - `MidNode`: `mid_node_gen` over a continuous window `W`; `mid_node` (`Wtip`) and `mid_nodeOf D` (`WtipOf`) instances.
    - `MidAux`: `wtip_re_nonneg_cell_gen` over a continuous window; `wtip_re_nonneg_cell` (`low_pt`) and
      `wtip_re_nonneg_cellOf D` (`low_ptOf`) instances; `slot_mid` unchanged.
    - `MidBodies`: `E4BodyOf D`, a verbatim copy of the `UniformEst` body of `UpperE4Of.E4Of D`, so
      `E4Of D = UniformEst (E4BodyOf D)` holds by `rfl` (checked against `E4Of`); `ETauBodyOf D` (`xsplitOf`).
    - `MidCore`: `mid_pt_core_genU` over site and width sequences `u`, `e` (tail hypothesis `AiryProdTailHypothesis`,
      `u = airyZero` below `N`, `e = 0` above `2N`), reals `dchi`, `x1` for the `chiTilde` derivative and `xj1` at `n`, and
      the `t1` bound `ht1` (from `t1_rel_airy` / `t1_rel_airyOf`). `mid_pt_core_gen` (same statement) and `mid_pt_core`
      (unchanged) are instances; `mid_pt_coreOf D` (datum top, `WtipOf`); `coshm1_eq_sinh_gen` over a real `r`.
    - `MidOv`: `mid_pt_ov_genU`; `mid_pt_ov_gen` and `mid_pt_ov` instances; `mid_pt_ovOf D`.
    - `MidAll`: `mid_pt_all_genU` (node by `mid_node_gen`, continuity by `wtip_re_continuous_gen`; sequence locals named
      `us`, `es`); `mid_pt_all_gen`, `mid_pt_all` instances; `mid_pt_allOf D`.
    - `MidShell`: `E8cellMidOf D` (`WtipOf D`, `coshm1Of D`); `e8cellMidOf D : UniformEstBuf (E8cellMidOf D)` (the old proof
      with the datum inputs `e1Of`, `site_data3Of`, `bridge_globalOf`, `epsUOf_eq`, `chiShOf_jet`, `McOf_pos_quantile`,
      `mid_pt_allOf`, `wtip_re_nonneg_cellOf`); Virasoro `e8cellMid` re-derived by transfer through
      `wtipOf_virasoro_eventually` (for large `c`, `WtipOf = Wtip` and `coshm1Of = coshm1` on `1 ≤ k ≤ 2N`).
    - `Cell8` (`E8cellOf D`, `e8cellOf D`, and the monotonicity lemmas) was assembled from the three shells, but nothing used it
      (`midCoreOf` takes the shells directly); the module is deleted (U11-B5).
    **`MidCoreOf D` is proved** (B3a below, `UpperA4MidCoreOf.midCoreOf`).
    `MidNearW` (done): `near_weightOf D` (`D : UpperDatum`, the Virasoro proof with the datum inputs
    `chiTildeOf_scaleHyp`, `weightHyp_wSharpOf`, `epsUOf_eq`, `high_closeOf`, `tilde_log_derivOf`, `width_weight_midOf`,
    `xj1Of_le_two_mul`); the Virasoro `near_weight` was deleted in U10-B5. The input `xj1Of_le_two_mul` was already on master (`UpperE8C5Width`); the Virasoro duplicate `xj1_le_two_mul`
    was deleted in the cleanup pass, and its two users apply `xj1Of_le_two_mul` at `virasoroOuterTipDatum`. `E8cellMidNearOf` is `near_weightOf`.
    The B3a consumers already have their datum forms: `E4BodyOf`, `ETauBodyOf`, `e8cellMidOf`, `mid_pt_allOf`, `mid_pt_ovOf`,
    `mid_nodeOf`, `wtip_re_nonneg_cellOf`, `etaSharpOf_sq_le_etaOf`, `mid_pt_coreOf`, `near_weightOf`.
    **Bridge rule, as applied in B2.** The sequence cores take the window and width as parameters, with their tail
    hypotheses. So no bridge (and no tip-side range condition) is needed inside any of them: the Virasoro form is the core
    at `uSite`, `epsU`, `deriv chiTilde`, `xj1`, and the datum form is the same core at `uSiteOf`, `epsUOf`, `chiTildeOf`,
    `xj1Of`. The range-dependent bridges (`chiTildeOf_virasoro`, `sigmaHatOf_virasoro`, `wtipOf_virasoro_eventually`) are used
    only for the Virasoro re-derivations (`e8cellMid`, the B5 step).
    **Of copies (the Virasoro copies were deleted in U10-B5; the datum forms are kept):** `coshm1_far_eq` (MidBk), `csub_term_eq` (MidCancel), `sigma_two_point`
    (MidX: its range reaches below `xiStar`, where the tip bridge fails) and `node_mem` (MidMono).
  - **B3a, `MidCoreOf D`: done (lane a4b1, 2026-12-04; each module built with its direct importers).** Headline:
    `UpperA4MidCoreOf.a4_regionIOf Dt : UpperA4.A4ConclOf Dt` (Lemma C13 (3), `cts:shifted-langer`; axioms
    `[propext, Classical.choice, Quot.sound]`), `= a4_regionI_ofParts Dt (e7Of Dt) (midCoreOf Dt (e7Of Dt))`, with
    `midCoreOf Dt (h7 : E7Of Dt) : MidCoreOf Dt`. Both are unconditional on the datum except the `E7` argument of `midCoreOf`,
    which `UpperE7.e7Of` discharges. Built in order: `E8cellMidNearOf D` (`UpperA4MidNear`, the datum form of `e8cellMidNear`;
    the Virasoro form is its transfer; with `etaSharpOf_sinh`, `etaSharpOf_nonneg`, `mid_pt_all_ewOf`), `UpperA4MidGeoOf`
    (`MidGeoConclOf Dt`, `CpreLowerAtOf Dt`, `mid_geo_allOf Dt`), `UpperA4MidFarCellOf` (`far_cellOf Dt`, `bridge_mid_lowerOf Dt`,
    `tauReg_lip_gen`), `UpperA4MidNearCellOf` (`near_cellOf Dt`, `Mid0StmtOf Dt`, `mid0_stmtOf Dt`) and `UpperA4MidCoreOf`.
    The Virasoro `far_cell`, `near_cell`, `mid_geo_all` and `mid_core` were deleted in U10-B5; the umbrella imports the new
    modules.
    **Of copies (the Virasoro statements were deleted in U10-B5; the datum forms are kept):** `far_cellOf` (`far_cell`),
    `bridge_mid_lowerOf` (`bridge_mid_lower`), `tauReg_lip_gen` (`tauReg_lip` becomes its instance at `b = xsplit P0 c`),
    `near_cellOf` (`near_cell`), `Mid0StmtOf` / `mid0_stmtOf` (`mid0_stmt`), `MidGeoConclOf` / `CpreLowerAtOf` /
    `mid_geo_allOf` (`MidGeoConcl`, `CpreLowerAt`, `mid_geo_all`), `midCoreOf` (`mid_core`, in `UpperA4MidFinal`).
  - **B3b, top: done (lane a4b1, 2026-12-04; `UpperFinalA4`, `UpperA4GW`; built with the direct importers, `UpperFinalAssembly`).**
    `UpperFinalA4.a4NOf (D : UpperDatum) : A4ConclNOf D` has **no hypotheses** (not `h7`: `E7` is `UpperE7.e7Of D`).
    The `nmin` of `A4ConclN` lives only in `MidCoreOf D`, so `a4NOf` goes through the nmin-carrying Mid part directly
    (`a4CoreNOf_of_parts`, `a4_regionI_of_coreNOf`), not through the nmin-free `a4_regionIOf`. Virasoro `a4N (_h7 : E7)`
    keeps its statement and is now the transfer of `a4NOf virasoroUpperDatum` (the `UpperA4.a4_regionI_of_core` pattern,
    with `vir_hsh`, `vir_hsN`, `mid_point`); so `a4N` no longer uses `cell1_core`, `low_core`, `mid_core`.
    `UpperA4GW.gw_a4 prob : A4ConclNOf (gwUpperDatum prob)` (`cts:shifted-langer`, `ctu:main`), checked at `probW2Q1_a4`
    and `probFracMu_a4`. The Virasoro `A4CoreN`, `a4_core_of_partsN` and `a4_regionI_of_coreN` were deleted in U10-B5; the
    datum forms `a4CoreNOf_of_parts` and `a4_regionI_of_coreNOf` are kept (they prove `a4NOf`).
  - **B5, retire the Virasoro A4 duplicates (done, U10-B5; branch `lane/fivew-a4b5x`).** The same method as U9-B5, on the text reference
    graph: a declaration of an A4 module is live if a declaration outside the A4 set uses it, or it is a headline (`a4N`, `a4NOf`,
    `a4_regionIOf`, `a4_regionI_of_core`, `a4_regionI_ofParts`), transitively; an identifier counts as a use only if its module is in
    the importing file's import closure, and `#print`/`#guard_msgs` lines are not uses. Deleted: every dead declaration of the A4
    modules that has no `…Of` form (`a4_regionI`, `a4_core_of_parts`, `MidCore`, `mid_core`, `a4_regionI'`, `far_cell`, `near_cell`,
    `mid_geo_all`, `e8cell`, `near_weight`, `mid_pt_core`, `mid_pt_ov`, `mid_node`, `node_mem`, `sigma_two_point`, `E4Body`, `ETauBody`, ... 104
    declarations) and `UpperA4Final.lean` (its `a4_of_e7` is replaced by the headline below); `UpperA4MidFinal` keeps `cell_exists_ge`,
    which `midCoreOf` uses. **Headline moves:** `UpperE7.a4 : UpperA4.A4Concl` moved from `UpperE7Complete` to `UpperFinalA4`, with proof
    `UpperA4.a4Concl_of_vir (UpperA4MidCoreOf.a4_regionIOf OuterStrip.virasoroUpperDatum)` (`UpperE7Complete` cannot import
    `UpperA4MidCoreOf`, which imports it for `e7Of`). `a4Concl_of_vir` is the transfer factored out of `a4_regionI_of_core`, which keeps
    its name and statement and is now `a4Concl_of_vir (a4_regionI_of_coreOf virasoroUpperDatum (a4Core_vir h))`. `a4N` and `gw_a4` are
    unchanged. **Kept Virasoro A4 declarations (non-`Of`, used outside A4):** `defectPt`, `tail_split_pt`, `cell_half`, `pt_defect_le`
    (E7NearSite, E7NearW, E7AiryGeom), `PrefA4` (A5 window files), `deriv_sq_lower` (A5Pi0Pointwise), `env_bound` (E7NearSite),
    `cpre_upper` and `d_small` (A5WindowOf), `prefA4_eq` (A5WindowDensity), `A4ConclN` and `a4N` (UpperFinalAssembly). **Dead datum
    forms** (`low_floor_offOf`, `mid_pt_coreOf`, `mid_pt_ovOf`, `mid_nodeOf`, `E8cellOf`, `e8cellOf`, `first_monoOf`, `low_monoOf`,
    `mid_monoOf`, `wtip_pt_factorOf`) were deleted in U11-B5, with the module `UpperA4Cell8` (it held only the last five) and the two empty
    plumbing modules `UpperA4MidFarGeo`, `UpperA4CpreLower` (importers import their imports directly); the generic cores (`low_floor_off_gen`,
    `mid_pt_core_genU`, `mid_pt_ov_genU`, `mid_node_gen`, `wtip_pt_factor_gen`) stay, because the Virasoro-side and datum-side declarations
    that are used are instances of them.
  - **Bridge rule found in B2.** The Virasoro bridges (`chiTildeOf_virasoro`, `qSubOf_virasoro`, `sigmaHatOf_virasoro`,
    `FexactOf_virasoro_ge`, `psiDeltaOf_virasoro_eq_near`) hold only on the tip side (`x ≥ ξ_*`, `k ≥ 2`, τ near 0). A
    Virasoro lemma whose range stays there is an instance of its `…Of` form; one whose range reaches below `ξ_*` needs
    a real-valued core or (last resort) an Of copy.
- **Order:** B1 can start as soon as the `E7Of` statement is frozen, so it runs in parallel with U9-B1..B4.

### U11: A5 (`UpperA5*` 144 files, 27.0k lines; Lemma C14 vacuum expansion, `cts:upper-vac`)

The top statement is `UpperA5FPFinal2.c14_vacuum (E1 … E10, ETauReg, ECsubReg) :
UniformEstBuf (C14Vacuum …)`. It is composed from `c14_vacuum_of_window` (E1, E3, E5, E6, E9) and
`WindowOf.c14_window_of` (E4cAll, E4b, E4bLobe, E4, E5, ETauReg, ECsubReg, E7, E8, E8vi, E10, and the finite part
from `FPFinal`).

- **The route is already the Lean's.** The relative Cardy error `windowCardyRelative = Re(cardyErrC)/Qfun` is
  `C¹`-bounded (`window_cardy_c1`). It is frozen with the shifted Jacobian
  (`windowPhysicalMultiplier = (1+r)/(1+c⁻¹ψ_δ'(τ)) - 1`, `window_multiplier_bounds`, `first_moment_num`). The far
  band uses the real `O(1/c)` relative error (`V_rep`). There is no `a_2` and no second Cardy coefficient anywhere.
  At general weight the inputs are `cardyComplexExpansion D.prob`, the lower bound `A(x) ≳ (2x)^p Q(e^{-4πx})`
  replacing `Qfun`, and `UpperE3VRep.V_repOf prob`, which already exists.
- **Key identity (proved, B0): density × comb amplitude is weight-free.** `density_mul_combAmpOf_eq D` gives the
  closed form `c^{-1/3}/c_* · α_C · (1-y²)/y² · y'(x) · |m_δ(iy)|` for `x > ξ_*` (only `hWslit_eq`, `hWslit_pos`,
  `gout_polar`, `FcOf_eq`), hence `density_combAmp_invariant`. Across the tip the density factors through
  `tipThermalOf D` (`windowCardyDensityOf_eq_thermal`); for `T` with `ThermalMatches D T` (proved at general weight,
  `gw_thermalMatches`) the comb weight is exactly Virasoro's (`windowCombWeightOf_eq_virasoro_slit`, and
  `windowCombWeightOf_eq_virasoro` on the tip neighbourhood including the lobe). The unshifted transform side is also
  weight-free (`transformWindowModelOf_eq_virasoro`). So `slitVacuumMain`, `qSlit`, `Tq` and the band primitives stay
  weight-free, and the FP and comb-side batches rewrite at the boundary instead of duplicating `Ggeo` algebra.
- **About 43 files (6.9k lines) are untouched**: FP Laurent and Gfin, freeze, Airy and Laplace window calculus.
  `UpperA5WindowSlit` and `UpperA5WindowTransformBound` had no importer and are deleted (U11-B5).
- **Batches:**
  - **B0, objects: DONE** (WindowCardy, WindowDensity, Density, Skeleton, FPPwF, HatPw, GxDens, GxAlg, ModelJac,
    WindowPhysical, FPI2Def; general-weight instances in `UpperA5CoreGW`, checked at `probW2Q1`, `probFracMu`).
    Exports: `windowCardyDensityOf`, `windowCardyRelativeOf`, `window_cardy_c1Of`, `FcOf_eq`/`FcOf_pos` (now in
    `UpperA5Skeleton`, deduplicated from `UpperE3Clause3`), `cardy_slit_constantOf`, `bandAmplitude_cardyOf`, the
    invariance identities above, `window_physical_pairingOf`, `F_boundsOf`, `pw_jetsOf`, `i2_pointwiseOf`,
    `gx_splitOf`, `c14_assemblyOf`.
  - **B1, band: DONE** (Outer, Band, BandPoint, BandMean, Detuning, Slit, Reduce, Assemble; general-weight
    instances in `UpperA5BandGW`, checked at `probW2Q1`, `probFracMu`).
    - `BandMean` needed only `c14_band_phase_boundOf D` (over `McOf`); `Slit` has `c14_combB_smallOf` with a bare
      `OuterDatum W K g1 G` hypothesis (instantiated by `goutWA_outerDatum_g1OutWA` at general weight).
    - The far-band threshold is that of `UpperE3VRep.V_repOf`, `c ≥ max 1 (24 · prob.totalShift)`; the Virasoro
      pointwise bound is re-derived through a core lemma parametric in the profile value, so no `chiSh` side conditions.
    - Exports: `C14BandOf`, `C14WindowOf`, `C14VacuumOf`, `c14_comb_band_ofOf D h1 h5 h6`,
      `c14_vacuum_of_windowOf D hG h1 h3 h5 h6 h9 hwin`, `gw_c14_comb_band prob` (unconditional),
      `gw_c14_vacuum_of_window prob hwin`. A5 now reduces to the window clause `C14WindowOf` (B2–B5).
  - **B2, comb side (needs the `E7Of` statement):**
    - **Part 1 DONE** (site model, midpoint, charts: WindowChart, ChartDeriv, ShiftBound, ChartReal, UpsReal, MidClean,
      Pi0Pointwise, SiteError, WindowSiteModel, Model{Integrand,Cut,Jac,Pt,X}, Chi1Le; weight-free and untouched:
      Mid{Core,Gronwall,Model,ModelSum,Weight}, WindowMidpoint, Model{Cov,Err}, AiryJacobian, JrawBound, WindowJets).
      Exports `SiteModelOutOf D T …`, `window_site_model_ofOf`, `SiteModelOutOf.comb_hypotheses` (the `hwC`, `hrad`,
      `hwin` inputs of `WindowHatSideOf`), `model_to_xOf_unif` (`T1` uniform in `P`), `chi1_le_chiTildeOf`, and the
      bridge `e10Of_of_virasoro : E10 → E10Of virasoroOuterTipDatum virasoroTipThermalDatum`. No Of copies.
    - **Part 2 DONE** (Window{Quad,Mass,CombQuad,CombEstimate,Moments,Signed,Multiplier,PhysComb,CombSide}; WindowFreeze
      and Window{Rate,Shell,FinitePart,J32,Airy,Laplace,Slit,TransformBound} weight-free). Exports `C14CombSideOf D T`,
      `window_comb_side_ofOf D T hT h7 h8 h8vi h10` (the `H1` input of `window_of_parts`), and in `UpperA5CombGW`:
      `WindowCombPackageOf D T τ0 a0 T1` (bundling `C14CombSideOf`, `SiteModelOutOf` and the six comb hypotheses
      `hwC`, `hrad`, `hwin`, `hchi`, `hGint`, `hSum` of `WindowHatSideOf`), `window_comb_packageOf D T hT`
      (unconditional given `ThermalMatches D T`), `gw_window_comb_side prob`, `gw_window_comb_package prob`.
  - **B3, Hankel side: DONE** (Hat{Win,Total,Assembly,Eodd,Etilde,J32,Jets,Remainder}, WindowHatSide, Gx{Err,Size,Win};
    HatDvX and HatComb are weight-free and unchanged; new `UpperA5HatChart` and `UpperA5HatGW`).
    - Export: `WindowHatSideOf D T τ0 T1` (the window split, the amplitude `Cpre` with the four pointwise conditions
      `FinitePartWindowOf` needs, and the Hankel-side `O(c^{-4/3} log c)` comparison `H2` of `window_of_parts`, given
      the comb-side window facts `hwC`, `hrad`, `hwin`, `hchi`, `hGint`, `hSum` as hypotheses), proved by
      `window_hat_side_of_contracts D T h4 h5 hτ hcs` and unconditionally at general weight (`gw_window_hat_side`).
    - `UpperA5HatChart` holds `window_chart_boundsOf`, `chart_derivOf`, `shift_boundsOf` over `OuterTipDatum`. B2 must
      re-derive the Virasoro `window_chart_bounds` (WindowChart), `chart_deriv` (ChartDeriv), `shift_bounds`
      (ShiftBound) from them, not prove a second datum copy.
  - **B4, finite part: DONE.** The finite-part chain is generic in the tip chart, so Virasoro and general weight are one-line
    instances of one proof. Only 9 of the `UpperA5FP*` files mention a weight-dependent object; the rest (Gfin, Laurent,
    Macro, Inst, Q*, Budget*, Range, Shift*, ... and `Ggeo`-side algebra, which is evaluated only on the slit `x ≥ ξ_*` where
    `windowCombWeightOf D T = windowCombWeight`) are untouched.
    - Generic cores (Virasoro re-derived under its old name in the same file): `chart_e_of_smooth`, `v_eq_gen`, `hi_close_gen`,
      `hzero_gen`, `WinChartBounds` and `chart_facts_gen` (abstract in `ψ`, `σ̂`, `x_split`), `core_ineq_gen` and `i1_site_gen`
      (abstract in `σ̂`, the split point and the comb weight), `i2_bandOf`/`wcd_comb_ROf`, `d2_pointOf` (abstract in `σ̂`, `χ'_1`,
      with the comparison `|a_1| + d ≤ κσ̂(y) → χ'_1 ≤ y` as a hypothesis), `F_cdOf`.
    - `UpperA5WinFP`: `FPSite` (the fields of `SiteModelOut` that the estimate uses), `FinitePartWindowGen D σf xsf chif cwf τ0`,
      `FinitePartWindowOf D T τ0`. `UpperA5FPFinal.finitePartWindowGen` is the one proof (the old 250-line glue, now abstract);
      Virasoro `finitePartWindow` is its instance.
    - `UpperA5FPFinalOf`: `finitePartWindowOf D T τ0 (h0 : 0 < τ0) : FinitePartWindowOf D T τ0` and `gw_finitePartWindow prob`.
    - For B5: `FPSite τ0 rs Cm P.toCutoffParams c (sigmaHatOf ..) (xsplitOf ..) (windowCombWeightOf .. T ..)` is the
      projection `⟨A, g1, Mw, h0, hMwC, hNR, hσR, hAd, hAb, hAid, hg1, hTay⟩` of `SiteModelOutOf D T ...` (B2 part 1).
      `finitePartWindowOf` uses `UpperA5Chi1Le.chi1_le_of_sigmaOf` directly.
  - **B5, final cleanup (U11-B5, branch `lane/fivew-b5final`): DONE.** Deleted: the unimported `UpperA5WindowSlit`,
    `UpperA5WindowTransformBound`, `UpperA4Cell8` and the empty modules `UpperA4MidFarGeo`, `UpperA4CpreLower`, `UpperE7EulerMac`; the five dead
    datum forms listed under U10-B5. `UpperA5WinFP.window_parts_core` (moved from `UpperA5WindowGW`) is the one bookkeeping proof: the Virasoro
    `window_of_parts` is its instance and `window_of_packages` uses it. About 800 docstring and comment mentions of retired declarations in kept
    files were rewritten (to the `…Of` form when one exists, otherwise reworded). **Kept on purpose:** the Virasoro A5 window chain
    (`UpperA5WindowOf.c14_window_of` and `c14_vacuum_of`, `UpperA5FPFinal2.c14_window` and `c14_vacuum`). Its hypotheses are the Virasoro
    `E`-statements (`E4`, `E8`, `E8vi`, `ETauReg`, `ECsubReg`, ...) that `UpperFinalAssembly` consumes, and the datum forms
    (`E4Of`, ...) are bridged to them only for large `c`, so `c14_vacuum` cannot be re-derived from `c14_vacuumOf` without the large-`c`
    bridges for those statements (only `e7Of_of_virasoro`, `e10Of_of_virasoro` exist). `joinR` and `d_small` of `UpperA5WindowOf` are shared with
    the datum assembly. The Virasoro headline `c14_vacuum` and `c14_window` keep their names and statements.
  - **B5, top: DONE (new module `UpperA5WindowGW`; `UpperGWUncond` for U12).**
    - `window_of_packages D T (hpkg : UniformEstBuf (WindowCombPackageOf D T τ0 a0 T1)) (hhat : WindowHatSideOf D T τ0 T1)
      (hfp : FinitePartWindowOf D T τ0) : UniformEstBuf fun rs _ C P c d => C14WindowOf D rs C P c d`. It is the datum form of
      `UpperA5WindowOf.c14_window_of` with its glue split: the Hankel-side half is `window_hat_side_of_contracts` (B3), so the
      assembly is a quantifier merge plus `window_parts_core` (abstract in the window split: `W = u - h`, `nh = -h` and the three
      estimates give `|W + d - sv| ≤ B1 + B2 + B3`) and `fpSite_of_siteModelOutOf` (the `FPSite` projection of `SiteModelOutOf`).
      **No reordering lemma was needed**: the comb package's `(C, C')` become `Cm` of the Hankel side and of `FPSite` and `Bmx` of
      the sample-sum clause; the window constant is `C' + (K + C') + K₄` with `K` after `(P, Cm)` and `K₄` after `(P, rs, CE, Cm, KC0)`.
    - `c14_windowOf D T hT h4 h5 hτ hcs` (Hankel-side contracts `E4Of`, `E5Of`, `ETauRegOf`, `ECsubRegOf`; the comb package and the finite
      part are unconditional), `c14_vacuumOf D T hT hG h1 h3 h4 h5 h6 h9 hτ hcs : UniformEstBuf fun _ _ CV P c d => C14VacuumOf D CV P c d`,
      and, unconditionally, `gw_c14_window prob`, **`gw_c14_vacuum prob`**, checked at `probW2Q1` and `probFracMu` (`probW2Q1_c14_vacuum`,
      `probFracMu_c14_vacuum`). Axioms `[propext, Classical.choice, Quot.sound]`.
    - **Virasoro `c14_vacuum` (`UpperA5FPFinal2`) is not re-derived**: it would need Virasoro-to-datum bridges for `E4`, `E8`, `E8vi`,
      `ETauReg`, `ECsubReg` (only `e7Of_of_virasoro`, `e10Of_of_virasoro` exist, and a bridge holds only for large `c` since
      `h0Of virasoroUpperDatum = h0Vir` only there), and the Virasoro hypotheses are what `UpperFinalAssembly` consumes. The Virasoro
      A5 chain (`UpperA5WindowOf.c14_window_of` and `c14_vacuum_of`, `UpperA5FPFinal2`) is therefore kept (see the cleanup bullet above);
      it is the cleanup target once the Virasoro `E`-statements are instances of datum ones (the glue of `c14_window_of`
      duplicates `window_hat_side_of_contracts` plus `window_of_packages`).
- **Order:** B1, B3, B4 and B2 can all run now (B0, `E7Of`, `ETauRegOf` are done); then B5. The `Slit` lemma
  `c14_combB_small` needs `OuterDatum D.Wslit (KedgeW w) D.g1 D.Gout` as a hypothesis (see U12).

### U12: general-weight assembly and the two-sided `ctu:main`

**Status (2026-12-05).** U12 is done. The upper assembly is generalised (`UpperAssemblyGW`), the A5 vacuum estimate is proved at general
weight (U11-B5, `UpperA5WindowGW.gw_c14_vacuum`), and both headlines are unconditional (module `FiveTerm/UpperGWUncond.lean`, imported from
the umbrella): `five_term_upper_gw_uncond prob := five_term_upper_gw_of_vacuum prob (gw_c14_vacuum prob)` and
`ctu_main_gw_uncond prob := ctu_main_gw_of_vacuum prob (gw_c14_vacuum prob)`, axioms `[propext, Classical.choice, Quot.sound]`, with
statements those of the `_of_vacuum` forms below minus `hV`.

- **Step 1, constants: done, all by `rfl`.** `Mixtures.c0StarOf w hw prob = FiveTerm.c0StarOf (gwUpperDatum prob).g1` (the
  `alphaTip` factor unfolds), `GeneralWeight.gamma0WA prob.w prob.hw (jetAmplitude_nullAmp prob) = (gwUpperDatum prob).gamma0`, and
  `(gwUpperDatum prob).gamma0 = gamma0Of (gwUpperDatum prob).g1 (gwUpperDatum prob).g3`. No lemma is needed.
- **Abstract assembly core (`UpperFinalAssembly`).** `UpperAssemblyConclusionG src W K G g1 γ0 h0F chiF xsF FcF`, `C14G`, `A4ConclG`
  and `assembly_of_packagesG` take the source, slit data, comb `h0F`, first site `chiF`, split `xsF` and `FcF` as parameters. The
  proof is the Virasoro proof with the names substituted. `assembly_of_packages` and `UpperAssemblyConclusion` keep their statements;
  they are now the instance at `(srcVir, h0Vir, chi1, xsplit, FcVir)`. **The core is abstract in `h0F`, not `h0Of D`:** the record fixes
  `I.h0 c d = h0Vir P c d` for every `c`, while `h0Of virasoroUpperDatum = h0Vir` only for `c` large (`h0Of_virasoro` takes `hsh`, `hct`).
  A datum instance cannot give the Virasoro conclusion for all `c`, so the Virasoro record uses the Virasoro functions directly.
- **`T` is not an argument of the assembly.** `C14VacuumOf D` takes no `T`. The upper assembly and headline are over `D` alone. `T`
  enters only through `c14_vacuumOf D T` (U11-B5), which supplies the hypothesis in the `C14VacuumOf` form.
- **Datum layer (`UpperAssemblyGW`, new module).** `UpperAssemblyConclusionOf D` (the core at `srcOf D`, `D.Wslit`,
  `KedgeW D.prob.w`, `D.Gout`, `D.g1`, `D.gamma0`, `h0Of D`, `chi1Of`, `xsplitOf`, `FcOf D`); `assembly_of_packagesOf D`; and
  `sharp_upper_of_packagesOf D hG …` (`sharp_upper_of_inputs` with `hG` a hypothesis, since `hG` is not an `UpperDatum` field).
  **Headline:** `UpperAssemblyGW.five_term_upper_gw_of_vacuum (prob : FixedWeightProblem) (hV : UniformEstBuf fun _ _ CV P c d =>
  UpperA5Assemble.C14VacuumOf (gwUpperDatum prob) CV P c d) : ∃ Cp c₀, ∀ c ≥ c₀, prob.Delta_best c ≤ P5(c) + Cp c⁻¹ log c`, stated with
  `Mixtures.c0StarOf prob.w prob.hw prob` and `GeneralWeight.gamma0WA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob)`. The other
  inputs are unconditional: `gw_membership` (A3), `gw_a1` (A1), `gw_a2` (A2), `gw_a4` (A4), `goutWA_outerDatum_g1OutWA` (`hG`).
  Axioms `[propext, Classical.choice, Quot.sound]`.
- **Step 2, two-sided `ctu:main`: done (`FiveTerm/CtuMainGW.lean`, `CtuMainGW.ctu_main_gw_of_vacuum`; unconditional form in `UpperGWUncond`).** Builds
  (`lake build FormalResearch.ModularBootstrap.FiveTerm.CtuMainGW`), axioms `[propext, Classical.choice, Quot.sound]`. Headline, with
  `g1 := Mixtures.g1OutWA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob)` and `g3` likewise (`ctu:g13`):
  `∃ Cm Cp c₀, 0 < Cm ∧ 0 < Cp ∧ ∀ c, c₀ ≤ c →` `c/Λ_V + A_opt c^{1/3} + c0StarOf g1 + c1Langer c^{-1/3} + d2StarOf g1 g3 c^{-2/3} - Cm c^{-1}
  ≤ prob.Delta_best c ∧ prob.Delta_best c ≤` (same main term) `+ Cp c^{-1} log c`. Matches `ctu:five` term by term: the main terms are
  the paper's `c/Λ_V`, `A_opt c^{1/3}`, `c_0^* = α_tip g_1`, `c_1^Langer c^{-1/3}`, `d_2^* = 2c_0^*/A_opt c_1^Langer - A_opt γ_0`
  with `γ_0 = gamma0Of g_1 g_3`; the errors are `-C_- c^{-1}` below (no logarithm, as the lower side gives) and `C_+ c^{-1} log c`
  above. The two sides' constants agree by `rfl` (`Mixtures.c0StarOf = FiveTerm.c0StarOf g1`, `gamma0WA = gamma0Of g1 g3`,
  `d2Of (c0StarOf g1) (gamma0Of g1 g3) = d2StarOf g1 g3`), so no reconciling lemma was needed. Proof: the two one-sided
  bounds (`generalWeight_ctu_five_lower`, `five_term_upper_gw_of_vacuum`) at the threshold `max (max c₀ c₁) 1`, with the constants
  replaced by `max · 1` (positivity is free: the bounds are monotone in `Cm`, `Cp` for `c ≥ 1`).
- **Virasoro check.** `UpperFiveTermVir` and `LowerMainVirasoro` build after the U12 assembly change (checked on the commit that adds `UpperA5WindowGW`).

**Plan (as written before U12 started; the status above supersedes it where they differ).**

- **The upper assembly.** `UpperAssemblyConclusion` (`UpperEstimatesA5` ~242), `assembly_of_packages` and
  `upperAssemblyGoalA5` become `…Of D T`, with
  `I : UpperMainInputs (srcOf D) D.Wslit (KedgeW D.prob.w) D.Gout D.g1 D.gamma0` and `h0 = h0Of D P`,
  `x1 = chi1Of`, `xs = xsplitOf`, `Fc = FcOf D`. The inputs are `gw_membership`, `gw_a1`, `gw_a2`, `a4NOf`
  and `c14_vacuumOf`.
- **The `OuterDatum` hypothesis.** `sharp_upper_of_inputs` needs `hG : OuterDatum …`, which is not an
  `UpperDatum` field. Take it as a hypothesis.
  - General weight: `goutWA_outerDatum_g1OutWA` (`gwUpperDatum` has `Gout = GoutWA`, `Wslit = WslitWA`).
  - Virasoro: `gout_outerDatum_g1Out`. `KedgeW 1 = Kedge` is propositional, not `rfl`, so the Virasoro
    re-derivation needs a `funext` step.
- **Quantifier order.** The order is `prob → ParamRange_i → P → CV → D → c`. It already absorbs
  `(w,Q)`-dependent `ν0(Q)` and `Kmin`, the A5 condition `ν0max ≤ kTip/10`, and `c ≥ 24 · prob.totalShift`.
  Fixing `prob` first is all that `ctu:Csub-wQ` needs.
- **Upper headline:** `five_term_upper_gw_uncond prob`. Re-derive `five_term_upper_vir_uncond` unchanged, including
  `UpperFinalUncond.upperAssemblyConclusion`.
- **`ctu:main` (new top file, about 100 lines):** combine `generalWeight_ctu_five_lower` with the upper headline and
  transport `Delta_best` along `ofProblem_Delta_best`. The constants agree after unfolding:
  - `Mixtures.c0StarOf w hw prob = jMinWA … = alphaTip * g1OutWA … = FiveTerm.c0StarOf (gwUpperDatum prob).g1`;
  - `gamma0WA = gamma0Of g1OutWA g3OutWA = (gwUpperDatum prob).gamma0`.

  Check this with `rfl`/`unfold` first. State `ctu:main` with the paper's `g1, g3` named
  (`g1OutWA`, `g3OutWA` of `jetAmplitude_nullAmp prob`).

### U13: companions (done, except the optional `c`-centred form)

- **`ctu:O1`: done.** `CtuO1GW.ctu_O1_gw`: for every `prob`, `∃ c₀ C, 0 ≤ C ∧ ∀ c ≥ c₀`, both displays
  (`|Δ_best - c/Λ_V - A_opt c^{1/3}| ≤ C`, `|... - c₀^*| ≤ C c^{-1/3}`) and the Theorem FW-C clause (every
  `AdmissibleSpectrum prob (c/12)` with all levels `≥ T_gap` has `c/12 + T_gap ≤ c/Λ_V + A_opt c^{1/3} + c₀^* + C c^{-1/3}`,
  from `theorem_fwC_le_T_V_unconditional` and `Δ_best = c/12 + T_V`). Both displays follow from `ctu_main_gw_uncond`
  alone (error scales `c^{-2/3}, c^{-1}, c^{-1}log c ≤ (3/2) c^{-1/3}` for `c ≥ 1`); `pmix_o1_common` is not needed.
- **`ctu:table`: done (closed forms).** `c_0^*` normalisation checked: `Mixtures.c0StarOf = jMinWA = alphaTip * g1OutWA`
  and `alphaTip = ξ_*/(4√2)` as in the paper; the closed-form rows below reproduce the paper's `c_0^*`, and the decimals
  of the paper's table agree with the closed forms (re-evaluated with `mpmath`, `verify_constant_term_universality.py`).
  No error found in the paper's table or in `ctu:piece4`.
  - `CtuTableBlocks`: the integrands are combinations of five blocks `q⁻²`, `1/(q(1+q))`, `1/(q(q+λ))`, `1/(a³b)`
    (`a = √q`, `b = √(1+q)`, `r = t/(1+q)`), each `Good` (integrable, with `∫` and `∫ (f - f 0)/t²`): antiderivatives
    `arctan t`, `r`, `arctan(κ r)`, `2π·shiftPrim`, and for `I₃` of `1/(a³b)` the antiderivative `Hr` in `r`; the `I₃`
    integrands of `bl1`, `blLam` reduce pointwise to `I₁` blocks (`(B_λ - B_λ(0))/t² = (λB₁ - B_λ)/(1-λ²)`).
  - `CtuTableTau`: `ℓ_μ = (n/2)/(((a+b)^n - 1) q a b)` (`n = 4μ`) is an explicit block combination for `μ = 1/2, 1, 2, 3`
    (identity proved after the parametrisation `a = (1-s²)/(2s)`, `b = (1+s²)/(2s)`); `I1Amp_*`, `I3Amp_*` for the four `μ`.
  - `CtuTable`: `tau1`, `tau3`, `g1_prob`, `g3_prob` (`ctu:g13`), and the rows `table_virasoro`, `table_ns`, `table_u1vir`,
    `table_w3`, `table_w4` (jets for all five; `c_0^*`, `γ_0` for NS and `U(1)^k × Vir`).
  - Not in Lean: the decimal values (quadrature evidence in the paper), the `c`-centred columns `B_0^*`, `d_{2,c}^*` (algebra
    from `c_vac`, `Λ_V`, `A_opt`), and `c_0^*, γ_0, d_2^*` of `𝒲₃`, `𝒲₄` beyond the jets.
  - Paper additions available (verified in Lean, not stated in the paper): `τ₁(2) = 2 + 4/π + 16√3/9 - 16√2 ξ_*`,
    `τ₃(2) = 14/3 - 428/(9π) + 592√3/81 - (16√2/3) ξ_*`, `g₃(𝒲₃) = 91/3 - 130/π + 1184√3/81 - (64√2/3) ξ_*`, and the `μ = 3`
    values through `M₁/₄ = (8/√15) arctan(√15/5)`, `M₃/₄ = (8√7/7) arctan(1/√7)`:
    `τ₁(3) = 2 + 4/π + 8(M₁/₄ + M₃/₄)/π - 24√2 ξ_*`, `g₁(𝒲₄) = 27 + 46/π + 64√3/9 + 16(M₁/₄ + M₃/₄)/π - 160√2 ξ_*`.
- **`c`-centred form:** `FixedWeightProblem` has no `c_vac`. Take `c_vac` as a parameter with
  `c̃ = c - c_vac`; `UpperFiveTermPaper`/`UpperFiveTermPhysical` hard-code `c_vac = 1`. This is optional; do it
  only if a consumer (`int:main` five-term corollary, `sr:single-level` first atom) needs it.

## 3. Practice for the packages

- **Generalise in place.** In each touched file, define `fooOf D …`. Re-derive the Virasoro declaration under its old
  name and statement at `virasoroUpperDatum` (and `virasoroTipThermalDatum`). Downstream Virasoro files (and
  `spinless_expansion`) then compile unchanged after every batch. Commits 9df81e76 (E4/A1/A2) and f8413bb8 (E8)
  are the models.
- **Check def bodies against their users.** When a definition body changes, `git grep` every unfolding user (the
  `rfl`/`unfold` sites listed under U10 and U11).
- **Build discipline.** Iterate with `lake env lean <file>` and use `lake build FormalResearch.<Module>` only for
  finished modules. Agents in parallel worktrees never share `.lake`. End each package with one
  `lake build FormalResearch.ModularBootstrap`.
- **Batch size.** Give a mechanical agent at most about 4-7k lines with a frozen interface, and start each batch
  fresh from this plan. Mechanical batches suit sonnet medium; the U9-B0, U11-B0 and U12 steps need sonnet high or
  the main agent.
- **Checks at each `gw_` headline:** `probW2Q1` (`c_0^* > 0`) and `probFracMu` (`μ < 1/4`), as for E6.

**Order and estimate.** The critical path is:
1. U10-B3 (U9 is done: `e7Of`, `gw_e7`).
2. U12.

Run in parallel with step 1: U10-B1/B2 and U11-B2 (U13 is done).

About 60k lines are touched, of which about 3k are new content (U9 3 files, U10 about 100 lines, U11-B0 about
1.5k, U12 about 0.5k).

## 4. Findings kept from earlier rounds

1. **Outer decay rate.** `e^{-πx}` fails for `μ_min < 1/4`. This is resolved by the two decay rates of
   `OuterStripDatum` (in `x` and `τ`; any positive rate with slack). The paper's `ctu:piece4-decay` was corrected on
   2026-12-03 to `min(r,1)^{1/2-j}(1+x)e^{-min(π,4πμ_min)x}` (`paper/CORRECTIONS.md`).
2. **Sign of `c_0^*`.** Resolved in the lower half by the sign-free near-threshold band feedback
   (`TwoEdgeBootstrap/BandFeedback`, `FixedWeightBand/NearThresholdBootstrap`). The upper half never assumed a sign.
3. **E9 at `p ≥ 2`.** Resolved: `gw_e9_uncond` splits the lobe at `1/n` (paper Step 3), and `UpperE9Hat`'s pointwise
   majorant is integrated against `dt = (2nx/3) dx`.
4. **`ν_0(Q)`.** Resolved by quantifier order (U12).
5. **Misattributions to avoid.**
   - `generalWeight_strip_bounds` is `ctu:strip`(1) for the Hankel continuation only.
   - `cardyComplexExpansion` bounds the remainder after the leading term and does not identify `a_2/n`.
   - `gw_Ggeo_eq_virasoro_slit` identifies only the leading geometric factor (ratio form, `ctu:moduli`).
   - `ctu:Csub-wQ` cancels only `(ξ_*/x)^p` at fixed `Q`.
6. **Possible paper simplification (not an error).** `constant_term_universality.tex` `ctu:main` Step 3 (around line
   512) splits off the second Cardy coefficient `a_2^{(w,Q)}(x)/c̃` of `ctu:V-exp`. The Lean A5 route needs only the
   `C¹` relative `O(c̃^{-1})` bound on compact windows (`window_cardy_c1Of`) and the real `O(c̃^{-1})` bound on the far band
   (`V_repOf`). The proof could cite those instead; whether to simplify the TeX is the owner's call.
7. **Off the critical path:** the two-term order-`p` Bessel/Hankel expansions. Region I needs only the holomorphic
   relative `O(1/n)` Hankel error and Cauchy estimates; the lower edge used a complex two-term `I_p` lemma
   (`generalWeight_edge_hankel_two`).
