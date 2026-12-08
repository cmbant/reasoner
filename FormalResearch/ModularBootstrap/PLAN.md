# Paper II (modular bootstrap at large c) — Lean plan

**Source.** QIprojects `CFT/modular_bootstrap/paper/` at `origin/main` `80acaed64` (2026-11-27; after PR 307 it includes PR 309
(Theorem SD-M2), PR 311 (integer-spin Part L), PR 312 (Lemma FJ), PR 313 (log-free lower remainders) and the editorial trims).
Master file `airy_scale_core.tex`, supplement `modular_bootstrap_supplement.tex`; Lemma U* is in the note
`CFT/notes/n2_ramped_comb.tex`. Three lemmas used by the five-term proofs of both papers are printed once, in the Paper I
supplement, from `CFT/common/`: FS.1 `fs:half-cubic` (signed CFU pairing, `fine_order_signed.tex`), FS.2 `fs:circle` (two-moment
good circle, `fine_order_circle.tex`), FJ `fj:lemma` (fine-order fold reduction, `fine_order_fold.tex`). Theorem FQ (`fq:main`,
`CFT/notes/five_term_quantisation.tex`) is the notes-level coefficient dictionary for both papers. Section 5.3 lists what changed for
Lean since the previous audit (`0932a6c6f`). The statement of `thm:spinless-expansion` used below is the corrected one of QIprojects `65fc9f075` (lower remainder `-C_- c'^{-1}`).

**Lean.** reasoner `master` (INT-4, PA1 at every fixed charge, multilevel `se:terminal-stability`, `dsl:one-level-clusters` at `(H_w)`, PM-2 consumer ports, `pmix:o1` comparison, `cts:edge-hankel` (2), FIVE-L (unconditional lower half at Virasoro), FIVE-U (unconditional upper half: `five_term_upper_vir_uncond`, hence `spinless_expansion` at Virasoro), the HB path for common sources (compactly supported signed Borel `lambda`) and finite mixtures (PM-S0, PM-3A, PM-3R, INT-2HB, HB1, `int:hb-integer`), PM-4, `scal:C1`/`C3`, `spinnotes:S1` (a, d, e); FT-CC with its Hankel
and fixed-weight instances; `IntRepairSonineInput` discharged, so `int:atom` is unconditional; all fourteen `s4:*` results
(`spinS4`); `sr:cor` barycentre, offset form of `se:3.3`, `s`-variable form of `bl:norm`). No lane is running; every open package
is unstaffed. Umbrella `FormalResearch.ModularBootstrap`;
declaration map: `THEOREM_MAP.md` (section "Modular Bootstrap" and the `Upper/`, `FoldTip/`, `TwoLevel/` sections after it);
reader-facing status: the Paper II section of QIprojects `docs/lean_status.md`.

This file says what is true now; git holds its history. Nothing is claimed formalised that is not on `master`, and a `.lean` file
existing is not verification. Under `FormalResearch/ModularBootstrap/` there is no proof placeholder, no `axiom` and no
`native_decide`; every headline named here has a `#guard_msgs` / `#print axioms` guard pinning `[propext, Classical.choice,
Quot.sound]`.

## Best next steps (prioritised; the smallest first concrete step of each)

FIVE-U is done (`five_term_upper_vir_uncond`, `spinless_expansion`; section 2.2), and so is the Hermite-Biehler (HB) path for
`CommonSource` and finite mixtures: PM-S0, PM-3A, PM-3R, INT-2HB, HB1 and `int:hb-integer` (sections 2.1 and 7).
Still open on that path: the exclusion above `A_2^*(A_1)` and the vague limit of the two-level clause (4) for mixtures (the mixture `D_2` lower bound and the positive-mass clause of `pmix:rigidity`(b) at `m_0 = 2` are proved, `Mixtures/MixtureClarkTransport`), and the original-chart vague limit for mixtures.
Paragraphs marked *proposal* or *design* come from external reviews (2026-12-01, 2026-12-02, 2026-12-05); each was checked against the source as stated (the
second against the TeX and the Lean source, no build), none is a decision, and its "Check" sentence names what is still unverified.

0. **FIVE-U packaging (done on `lean-fiveu-paper`).** Items (a)-(e) of the 2026-12-02 audit are in Lean: (a) audit guards in
   `FiveTerm/UpperFiveTermPaper.lean` (`#print axioms` on `five_term_upper_vir_uncond`, `spinless_expansion`,
   `Crossing.theorem_fwC_le_T_V_unconditional`); (b) `spinless_expansion_paper` (`P5 n`, `∃ Cm Cp n₀`, `24 ≤ n₀`); (c) `spinless_spectral_gap`;
   (d) `spinless_expansion_physical` in `FiveTerm/UpperFiveTermPhysical.lean` (`P5phys c` with `c = n + 1`; the remainder
   `P5(c-1) - P5phys c` is `O(1/c)` by mean-value bounds, `remainder_bound`); (e) the stale "open" docstrings of `UpperMainInputs.lean`
   and the `E4cAll` row of `FIVEU_DESIGN.md` are reworded. `thm:spinless-expansion` and `cts:lower-main` move partial -> done.
   Not done: the optional factoring of the strictly feasible witness out of `sharp_upper_of_family` (a refactor, no statement changes).
1. **`sd:R` (done; `Spin/SpinDRConc.lean`, `SpinDRConcRates.lean`, `SpinDRPremise.lean`, `SpinDRPaper.lean`, `Upper/Rigidity/SpectrumCorollaryPaper.lean`).** *Concentration clause (`SpinDRConc*`).* Variable `n = c - 1`
   (`SpinMarginalData.cp`), `eta = T_V(n) - tau` (`SpinMarginalData.eta`), marginal `S.rad j` = `toRadAdmissible`, window `{t > 0 : |u(t) - a| <= r}`
   with `2 r` at most the distance to the other nodes, normalisation by the window mass of `spectralMeasure` (`clusterMean`, the weighted
   measure `spectralWeight * nu` of `dsl:hb-mass`). Route as planned, with one simplification: the later clusters use `hb_mass_second_moment` with
   `HermiteBiehlerData.airy` and `airyHbClusterData` directly (as `one_level_near_opt_first_moment` does), so the `ShellHBData.airy` hand-over
   was not needed. Statements: `eta_nonneg` (`le_constrainedThreshold_of_crossingMeasure` at the empty set, `constrainedThreshold_empty`;
   holds for every `j`, no gap premise), `eta_littleO` (Gap and `virasoro_corollary_E1_unconditional`), `first_cluster` (normalised mass
   `>= m > 0`, mean `|t - T_V| <= C eta`; scalar form `first_cluster_core` for any vaguely Airy sequence), `later_cluster` (every `k >= 1`;
   centre `tStar` = the common node of `one_level_clusters`, independent of the measures, mean `(t - tStar)^2 <= C n^{1/3} eta`; scalar form
   `later_cluster_core` uniform in the measure), `first_cluster_log`, `later_cluster_log` (hypothesis `LogGap`: `tau >= T_* - C_- log n`),
   and `sdR_concentration_at_optimum` (`Spin/SpinDRConcRates`: `optimum_logGap` from `spinS4` gives `tau_max(Omega_L) >= T_* - C_- log n`; for
   any measures carried by `Omega_L(tau_max)`: first displacement `O(log n)`, later second moments `O(n^{1/3} log n)`, rms `O(n^{1/6} sqrt(log n))`).
   *Assembly (`Spin/SpinDRPaper`, 2026-12-07).* `sd_R_paper (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)` has three parts. (i) `sdR_conclusion :
   forall S : SpinMarginalData, SDRConclusion S` (under (Gap), the `SpinMarginalData.gap` field): the marginals are Virasoro crossing measures
   carried by `[tau_j, infinity)`; `SigmaConclusion` and the vague limit; **`SrCorConclusion`** (`Upper/Rigidity/SpectrumCorollaryPaper`, every clause of
   `sr:cor` as one `Prop`, `srCor_of_vague` from the vague limit alone: masses for closed and open windows, positions with the `O(r)` rate, heavy atoms,
   barycentre difference, single-level ratios and `R_n -> 1`, `sr:eD1` and its `o(n^{1/3})` form, `c_*` to six decimals); `eta >= 0`; the first and
   later cluster bounds; under `LogGap` the `O(log n)` and `O(n^{1/6} sqrt(log n))` rates (the rms form added). (ii) The near-optimality paragraph
   (`Spin/SpinDRPremise`): `gapCondition_of_nearOpt_quadrant` (Theorem S4, `spinThrInf_liouville_lower`) and `gapCondition_of_nearOpt_int` (`isl_main_paper`,
   `spinThrInf_int_lower`, under the certificate hypotheses `E`, `E'`), via monotonicity `certifiedThr_mono` of `T^B_Omega` in `Omega` and the class
   inclusion `spinThrInf_le_certifiedThr` (`B` in `Abar_spin`, exact on subsets of the quadrant); hypotheses: `Omega_j` closed, swap-invariant, in `E_{B_j}`,
   containing `spinConeB 0` or `integerSpinCone 0`, and `forall delta > 0, eventually T^B_{Omega_j} - delta n^{1/3} <= tau_j`; conclusion
   `exists hgap, SDRConclusion` for every sequence of spinning crossing measures on `E_{B_j} cap {t_L + t_R >= tau_j}` (the measures need not be carried by
   `Omega_j`, as in the TeX). (iii) `sdR_rates_at_optimum`: the rates at `tau_max(Omega_L)` for every `c_j -> infinity` (a tail shift removes the
   `c_j >= c_1` of `sdR_concentration_at_optimum`), with the rms form. Differences from the TeX: the sequence data (`c_j >= 25`, `tau_j > 0`, `B_j >= 0`)
   hold for all `j` rather than eventually; closedness of the supports is not used.
2. **PM-5 assembly (done; `Mixtures/PmixMain.lean`, `Mixtures/PmixComplete.lean`).** Top-level complete packages `pmix_main_complete` and
   `pmix_dominated_complete` (`Mixtures/PmixComplete.lean`, via `Mixtures/PmixMainClauses.lean`, `Mixtures/PmixDominatedClauses.lean`,
   `Mixtures/PmixDominatedComplete.lean`) assemble Theorem PM (`pmix:main` (1)–(5)) and Corollary PM-S (`pmix:dominated` (a)–(c),
   Laplace-positive signed Borel `lambda` via `CommonSource.ofCriterion`) in the original parameter `c = n`, with base clauses upgraded in
   place in `Mixtures/PmixMain.lean`: (1) `pmix_main_1_two_sided`, `pmix_main_1_Delta`, `pmix_main_1_liminf`, `pmix_main_1_levels` (every
   positive mixed crossing measure at `0 < c - 12 r_min`, `12 S'_max <= c - 12 r_min` with unified `D_m, D_p`, plus discrete corollary
   `pmix_main_1_levels_discrete`); (2) `pmix_main_2_compact_F`, `pmix_main_2_duality` (exact fixed-charge attainment of `T_mix(n)`, weak
   extremal `g_*` with support in `{g_* = 0}`, infinite-order LP limit via `DualityLP.ds_LP_compact_src`, `int:obstr`(a)),
   `pmix_main_2_weak_eq` (six-quantity large-`n` equality chain), and `pmix_main_2_integer` (sharp `C n^{17/6} / (log n)^2
   exp(-L(xi_*) n - Gamma_* n^{1/3})` prefactor from `Integrality/IntMainSrc`: `int_main_gap_src`, `int_main_gap_mixture`, with
   `Integrality/IntMain.int_main_gap` re-derived from `int_main_gap_src`); (3) `Mixtures/MixtureOneLevelComplete`
   (`mix_optimiser_first_cluster` single-atom `tau_j = T_*(n_j) + o(n_j^{1/3})`, `mix_vague_and_no_escape_orig`, attaining corollary
   `mix_attaining_vague_and_no_escape_orig`, full `mix_one_level_clusters` with Langer-chart `psiTildeSrc` zero orders `1` and `2` and
   `dsl:d1-asym`), `Mixtures/MixtureRigidityR` (qualitative `(R1)`–`(R3)` with `tScale (c n - 12 r_min) (z n)` zero spacing), and
   `Mixtures/MixtureD1` (`pmix_D1`); (4) `Mixtures/MixtureClarkAssembly` (`pmix_main_4_full`) and `Mixtures/MixtureClarkComplete`;
   (5) `Mixtures/MixtureHBLevels` (`MixHBLevelStatement`: attainment of `B_n = M.hbB`, weak extremal `g_*`, infinite-order LP limit;
   analyticity stated via `AnalyticOnNhd` + `hankelContinuationW` in `c - 12 r_min`), `Mixtures/MixtureHBClusters`
   (`gt_hb_clusters_mixture` via `IsMixHBClusterPoints` including weak-extremal existence, prescribed-raw and inactive-set theorems),
   `Mixtures/MixtureHBMass`, `Mixtures/MixtureHBRawMass` (`IsMixHBClusterPoints`-tied shrinking-window and exponential-slack raw mass),
   `Mixtures/MixtureHBRawMassGeneral` (general `eta e^{q D} / D -> 0` at `k = m_0` and `c^{1/3} eta e^{q D} / D^2 -> 0` at `k > m_0`
   criteria of `dsl:hb-mass` in the original chart), and `Integrality/HBIntegerClustersMixture`; and for `pmix:dominated`,
   `Mixtures/SourceD1` (`pmix_dominated_D1`, `src_near_opt_no_escape`) and `Mixtures/VacGeneralFR`. Quantitative Theorem R and the cluster-position rate are done
   separately for mixtures and dominated sources (`Rigidity/QuantRigidityRatesMixture`, `QuantRigidityRatesSrc`: `rig_R_rates_mixture`,
   `rig_R_rates_dominated`, `sr_single_level_position_rate_mixture`, `sr_single_level_position_rate_dominated`), and the `int:main`
   corollary clauses (cluster-mass equivalents, `e^{-alpha n}` concentration, Airy rigidity of the integer optimisers) are in
   `Integrality/IntMainClusters{,Mixture}` (item 2 of the INT-3 step in section 1.1). Not formalised: the `pmix:D1` shrinking-window
   refinement `r_j -> 0` (a clause of `pmix:rigidity`(a)), and positive vacuum slack `C_vac > 0` in `ftlfw_hb_mixture` /
   `dominated_ftlfw_hb` (`wone:ftlfw`; `ftlfw_hb_commonSource_slack` exists for `CommonSource`).

3. **INT-7 `int:cont-spin` (done; Lean `Spin/SpinContMain`, `Spin/SpinContSwap`).** The statement is proved, with the integer lower bound, attainment, the integer-real comparison and the five-term upper chain unconditional (`int_cont_spin`, constants `C_4 = C_- + 2` from `s4:S4`), and the swap-invariant lower bound (`int_cont_spin_swap`). Construction: `shell_inv_agg` on `spinShellSetup` with the aggregated step `spinShellSetup_aggStep` (the six draft modules `Spin/SpinCont{Helpers,Asymp,Cells,CellExtract,ShellSetup,AggStep}.lean`, compiled and guarded; the asymptotic hypothesis is discharged by `spinCont_shell_asymp`); `spin_int_measure` (`Spin/SpinContMeasure`) gives an integer-counting measure in the `t`-plane, supported in `staircaseT`, with the crossing identity; `isIntegerCounting_tsum_atoms` (`Spin/SpinContIntSum`) makes the countable sum integer counting; `spin_swap_symmetrize` (`Spin/SpinContSwap`) gives the swap clause from the source-one-half construction (`kappa = 1/2`). The only cos2d input is the existence form of `cos2d_repair`, which is all the proof uses; the operator form stays unstated.
4. **General weight: `pmix:liminf`, then FIVE-W (done).** *Review 2026-12-02 (external, checked against the Lean where noted):* (i) A5 is the Cauchy identity
   `J = int s_n dmu_g + int K_eps dmu_g = O(n^{-1/2} log n)` **without** a vacuum term (as `virasoro_dual_id`; the `gVac/(2 pi M)` term belongs to the
   combined C7 identity via `int dmu_g = -gVac/(2 pi M)`); `GW_ROUTE.md`'s A5 contract had it wrong, the agy run-3 statement is correct.
   (ii) For A6/A8 derivative control use the log-coordinate phase formula `theta(s) = (1/pi) int_0^oo [F(s+r) - F(s-r)]/sinh r dr`, `F(s) = f(e^s)`,
   `f = log(A(x)/A(xi_*))` (checked: substitution `u = t e^r` in the Schwarz integral), giving `||theta^(k)||_1 <= (2/pi)(int r/sinh r) ||F^(k+1)||_1`
   with no principal value; work with the complex coefficient `B(v) = M_eps(iy)^2 Gout/|Gout|`, no global `arg`. (iii) A6: one IBP in the existing CFU
   chart (`LowerKedgeCfu.virV`, `virMGeo`) with ratio `H = A/(1 - e^{-4 pi x})^2`; error `O(n^{-1/2})`; moving join handled by the uniform coarse CFU on
   `v' ~ R ~ n^{1/2}` to a fixed distance, then `virasoro_kedge_outer_of_delta` as model. (iv) A7 error table (all `o(n^{-1/3})`): Airy residue and
   defect pairing `O(R^{-3/2} eta_R)`; `X + Y_win` `O(n^{-2/3} R^{-1/2} eta_R + eps n^{-2/3} R)`; `Y_out - K_out` `O(n^{-1/2})`; J `O(n^{-1/2} log n)`;
   `[0, v_0]` cutoff `O(n^{-2})`; the positive-lobe taper needs `int_0^R u^12 |f| = O(1)` from `LemmaQSrcData.part2` (not from mass one alone);
   orthogonality against `Ai Bi` is only `O(n^{-1/4})` and is not used. (v) A8: freeze `P` and complex `B` with `|P'| <= C P/zeta`,
   `|B'| <= C(1/zeta + 1/n)`, `zeta >= zeta_min/2 ~ n^{1/2}`; keep `|B| = W_eps <= C min(1, eps^{-2} e^{-2 pi v})` when integrating over centres.
   *Optional extension (not a proved result):* the same lower route for finite rebased `CommonSource` with amplitude `A` would give
   `liminf (T_weak - TStar) >= j(w,A)`, by PM.13's Jensen identity stronger than the component minimum; do the fixed-product case first.
   *Mixture transport (review section 4, short):* the original-chart vague limit for mixtures follows from `src_hb_vagueLimit`, `src_hb_atom_tendsto`
   and the exact affine transport `u_n = l_n o u_n'`, `l_n(s) = (m/m') s + beta xi_* m (m^3 - m'^3)`, `m = n^{1/6}`, which also discharges the
   local-finiteness hypotheses of `rebase_vague_iff` for measures carried by `[tau, oo)` (`pmix:rebase`(c) TeX corrected, QIprojects `64dcb57a2`);
   upper exclusion in clause (4) from the upper half of `mix_hb_threshold` and support monotonicity.
   *Paper I/II sharp lower proofs (applied, QIprojects `3b6c1ace1`):* `ct:dyadic`(1)/`ctl:dyadic` now state the one-radius top-scale bounds at `R_J`
   (plus `ctl:comp` for `R ~ R_J`), matching `CtBandTop.hankel_top_moments` and `LowerPass2Top`; the multiscale bound and `ctl:dyadic` (former `ctl:half`, removed in QIprojects `5286547c2`)/`ctl:dyadic` (former `cts:half`, removed in QIprojects `5286547c2`) are withdrawn. Paper I `gt:7.12a` radius
   differences: `r_a - r_b = 2(T_a - T_b)/(r_a + r_b)` with `ct_upper`, S; `gt:7.10` packing needs an external Schwartz LP bound (not local). *In progress (mesoscopic-circle route, proposal (a)):* `GeneralWeight/` on `master` has A1 `nearThreshold_psiTilde_c1`,
   `generalWeight_nodes_lower` and A3 `mesoscopic_good_circle` (proved, any `FixedWeightProblem`), and the assembly A9
   `generalWeight_T_weak_c0_lower_of_inputs` / `pmix_liminf_of_mesoscopic_inputs` under three named inputs: `LowerChart (c0StarOf ...)` (A2,
   by parameterising `LowerChartMain` over `GoutWA`), `MesoscopicCombinedInput` (A4-A7) and `MesoscopicBoasInput` (A8), both restricted to
   thresholds `T <= virasoroDeltaChart c (a_1 - delta_*)`. Route outline and per-step statements: `GeneralWeight/GW_ROUTE.md` (the
   route report of the first run; its section 1 checks proposal (a)'s unverified points, unreviewed). Done since: A2 (`OuterPhaseChart`, so the assembly
   `AssemblyChart` needs only the two mesoscopic inputs), A4 (`LeadingCardyHankel`), A5 (`LeadingDualId`) and A6 (`KedgeOuter`, `GwHalfCubic`, `GwKedgeSaddle`, `CoarseCfuOuter`). A7 (`Mesoscopic{Rosc,Window,Tails,Combined}`), A8 (`MesoscopicBoas{,Growth,Freeze}`) and the wire-up (`GeneralWeight/Main`): **`pmix:liminf` is unconditional** (`pmix_liminf_unconditional`, every `MixtureData`) and so is the general-weight weak lower bound (`generalWeight_T_weak_c0_lower`: `T_weak >= T_* + c0StarOf - o(1)`, the lower half of `ctu:c0`). The one headline consumer of FIVE-W is `pmix:liminf`, and
   `pmix_liminf_of_component_c0` (`Mixtures/O1Liminf`) consumes only a component bound `T_weak >= T_* + c0_i - o(1)` (checked: no upper
   bound, no `c_1^Langer`, `d_2^*`, `gamma_0`; `c0_i` is an arbitrary real in the statement). FIVE-W proper (`ctu:main`, `ctu:O1`, `ctu:table`, ...)
   is **done and unconditional at every `FixedWeightProblem`**: `UpperGWUncond.ctu_main_gw_uncond` (two-sided) and `five_term_upper_gw_uncond`, the lower half `FiveTerm/LowerCombinedAssembly.generalWeight_ctu_five_lower` (no sign hypothesis), `CtuO1GW.ctu_O1_gw` and the `ctu:table` closed forms; design and retirement record in `FiveTerm/FIVEW_DESIGN.md`.
5. **Housekeeping (S).** `FiveTerm/LowerGoodMain.lean` is imported by no module (proposal (h)); the umbrella docstring and `LowerMainDefs`
   still list it. Docstrings of `Spin/SpinMoment{,Comb,Endpoint,Pair,Volterra}.lean` cite SD-M2 (5.4). Optional in-place edits listed in 2.1 and 2.2.

**Proposals from the review (2026-12-01).**
- *(a) Mesoscopic-circle proof of `T_weak >= T_* + c0* - o(1)` for `pmix:liminf` (proposal, external review 2026-12-02 section 1; not in the TeX).*
  Target only the weak lower bound consumed by `pmix_liminf_of_component_c0`. Notation `n = c~`, `p = w-1`, `F = Psi~_V`, `M[g] = 1`; counterexample
  with `T <= T_* + c0* - delta`, least threshold `t_1(g)`, `u_T = a_1 + O(n^{-1/3})` from the `O(1)` lower bound.
  *Scales:* unfolding radius `B = n^{1/4}` (`|u| = B^2 = n^{1/2}` inside the chart cap `A_n^2 ~ n^{2/3}`), good circle `R = r^2`, `r ~ B`, Lemma Q rate
  `sigma_n = C n^{-1/3} log n` so `sigma_n B = n^{-1/12} log n = o(1)`.
  *A (least threshold, C^1).* `isWeaklyFeasible_leastThreshold`, `att_of_upper_threshold_src`, and `airy_blnorm_s_src` (zero slack; it asks only the upper
  hypothesis `(T - xiBar c)/c^{1/3} <= A_opt + eps`, no violator) give `psiS -> normProfileS airyExtremal` and the derivatives uniformly on every closed ball `|s| <= m + 1`,
  for either sign of `u_T - a_1`; so `F(u_T) = 0`, `F' <= -kappa < 0` near `a_1` (limit slope `-Ai'(a_1)^2/(2 L_*)`), with no `teb:quant_c1_near`.
  *B (circle).* `G(w) = (1 - w^2/B^2)^2 w F(-w^2) e^{4 i w^3/3}`: on `|w| = B` Lemma Q gives `|G| <= (4C/B) sin(theta) e^{sigma_n B sin theta}`, arc mass `O(1)`; on the
  diameter `int|G| <= int_{-B^2}^0 |F| <= 1`; Cauchy on the half-disc and `int |z - t|^{-1} dA <= C B` give `int_annulus |G| dA = O(B)`; with the chart
  `phi_n` (`phi_n - id = O(n^{-1/3})`, `phi_n' - 1 = O(n^{-1})`, from `fj_inverse_chart`) the area change of variables gives `int_{r0}^{1.5 r0} eta(r^2) dr = O(B)`; Markov plus
  `lowerGoodSet_measure` (`>= r0/36` for `r0 >= 10`) selects `R ~ n^{1/2}` with `eta(R) = O(1)` and the Airy phase condition `lowerGood_circle_of_phase`.
  *C (dual identity, kernels).* First-term Cardy/Hankel expansions at relative `O(n^{-1})` (`besselI0C_two_term_sharp` with the `1/(8w)` term dropped gives
  `O(e^{Re w} |w|^{-3/2} + |w|^{-1/2})`; `I_1`, `I_j` by Cauchy and recurrence), coarse local CFU `K_edge(x'(phi_n(u))) = -pi (Ai Bi)'(u) + O(n^{-1/2})` by parity division
  and one integration by parts, matched outer region by `-pi (Ai Bi)'(-v) = -sin(4 v^{3/2}/3) + O(v^{-3/2})`, fixed-`delta` stationary phase beyond.
  *D (combined identity, Boas).* `cts:combined-residual` with coefficient one; cutoff `v_0 = n^{1/3}` (`zeta_min ~ n^{1/2}`); Boas by `boas_local_lower` with first-derivative freezing only;
  `phi_n(a_1) = a_1 - (c0*/c_*) n^{-1/3} + o(n^{-1/3})` from `g1OutWA_eq`; first node `f(a_1) >= kappa_2 delta n^{-1/3}` against `P_R(W_6 f) + g_vac/(2 pi) <= o(n^{-1/3})`.
  *Reused (exists, generic):* `airy_blnorm_s_src`, `att_of_upper_threshold_src`, `isWeaklyFeasible_leastThreshold`, `SourceLemmaQ` (`LemmaQSrcData.part2`, type II envelope with
  `generalSigma`), `lowerGoodSet_measure`, `lowerGood_circle_of_phase`, `lowerGood_inv_norm_area_le`, `lowerGood_airyEnv_ratio_le`, `besselI0C_two_term_sharp`, `odd_holomorphic_factor`,
  `fj_inverse_chart`, `boas_local_lower`, `g1OutWA_eq`, `edge_hankel_exp_small` (to be checked for use at general weight). *Virasoro-only today (needs parameterising):*
  `LowerGoodArea.lowerGood_GReg_poisson_bound`, `LowerGoodWtilde` (`LowerFirstGood virasoroProblem`), `LowerKedgeHalfCubic*` (`virPoly`), `LowerKedgeOuter.virasoro_kedge_outer_of_delta`
  (fixed `delta_hi > 0`, `x' >= xi_* + delta_hi`, error `C/c'`; not usable at `delta = n^{-1/6}`), `LowerBoasGrowth*` (polynomial prefactor generalisation). *Genuinely new:* the envelope-to-circle theorem from
  `SourceLemmaQ` (steps B), the general-weight leading Hankel/Cardy dual identity, the coarse CFU theorem and matched outer kernel at general `(w,Q)`, polynomial-growth Boas, the contradiction
  assembly. Rough size 3-5k lines (M-L), less than FIVE-W (XL). The sharp C7a-C8 route stays for the fine five-term statement.
  *Checked 2026-12-02:* every named declaration exists with the stated content; the scale arithmetic (`sigma_n B`, the arc and diameter bounds and the cancelling taper against `1/sin theta`,
  the annulus area bound and Markov selection, `R^{-3/2} = n^{-3/4}`, `n^{-2/3} R^{-1/2} = n^{-11/12}`, `(v_0/R)^{12} = n^{-2}`, Boas freezing `L_0/zeta_min = n^{-1/2} log n`, exponent change `B n^{-1/3} = n^{-1/12}`,
  every table entry `o(n^{-1/3})`), the existing `ctl`/C7 structure (macroscopic `eta <= C c'^{-1/3}` needs the sharp bootstrap; at `R ~ n^{1/2}` only the envelope), and that the `H_+^2`
  orthogonality (`O(R^{-1/2}) = n^{-1/4}`, not `o(n^{-1/3})`) is indeed unusable and unused by `cts:combined`. *Not checked (so not in the TeX):* the leading dual identity at relative `O(n^{-1})` with the
  `sqrt n` normalisation (`O(n^{-1/2} log n)`), the coarse CFU and outer-kernel estimates at general `(w,Q)` (the review's own caveat), the transport from `psiS` back to the `u`-density `F` and its derivative
  at `a_1`, the stationary-phase gap between `R'` and the fixed cutoff, the polynomial-prefactor Boas growth, and whether the `O(1)`-mass `eta` is enough for the positive-lobe and window pairings at
  every place `cts:combined` uses `eta_R`. Nothing found wrong; the route is promising but not yet a proof, so it stays a proposal. Check first: write step C against `cts:cauchy-dual` and `ctu:main` Step 0.
- *(b) `teb:quant_c1_near` by generalising `teb_quant_c1_hb_typeII` in place.* `FixedWeightBand/HBQuantC1.lean` (692 lines) is stated for any `D : ShellHBData`
  (the Airy one-level case included) and nothing under `SignUncertainty/` imports it (its callers are `FixedWeightBand/HBMain` and `Mixtures/SourceHBSlackMain`), so an in-place edit
  does not touch Paper I's closure, unlike `QuantC1Airy` (1,356 lines, imported by `SignUncertainty/HankelQuantC1`), whose copy the plan used to propose (about 1.3k lines).
  Proposal (a) as now written does not need it (BL-N derivative convergence covers both signs of `u_T - a_1`). The review says the change takes about 30 lines. Not verified, and doubtful: the theorem carries the violator hypothesis `D.tm < u_T` (it is used several times in the
  compactness argument), while `teb:quant_c1_near` allows `u_T >= a_1 - K_1 c^{-1/3}`; the change reaches the limit argument and the conclusion shape. Check: each use of `D.tm < u_T`.
- *(c) FJ (2) is already generic.* `fj_inverse_chart` (`FiveTerm/LowerFoldChart`) takes arbitrary `mu`, `lam` and `psi` with uniform jet bounds; Virasoro enters only through the chart datum. No generic FJ (2) needs planning;
  FIVE-W needs its chart datum `psi` at general `(w,Q)` (the C9 dictionary and jets). FJ (1), the fold reduction, is still not formalised.
- *(e) A phase-free FS.2 good-circle lemma before FIVE-W.* Verified: FS.1 is shared Lean (`SignUncertainty/FineOrderSigned*`) and FS.2 is not extracted (its proof sits inside Paper I's `ct_dyadic_radius`; Paper II's `lowerGoodSet` is `FiveTerm/LowerGoodCircle`).
  Not verified: that the general-weight lower bound of (a) needs it. Superseded for (a): its mesoscopic route uses only the area/change-of-variables part and `SourceLemmaQ`, not FS.2 moments. Needed only for the sharp FIVE-W route.
- *(f) FIVE-W size.* Verified: `FiveTerm/Upper*` is 870 files and 173.6k lines, of which 636 files (124.5k lines) use Virasoro-specific names (`srcVir`, `h0Vir`, `EeExt`, `UpperDesign`, `virasoro*`); only the 179-line `UpperMainInputs` is stated over general data.
  So FIVE-W is not an instance of a general FIVE-U. The review's "20-40k+ lines" is its own guess, and `ctu:tip-window`, `ctu:tip-kernel` (both for either sign of `c_1^{(w,Q)}(delta)`) are in the TeX; whether Lean's Virasoro construction covers only `c_1(delta) > 0` was not checked.
- *(h) `LowerGoodMain.lean`.* Verified: no module imports it (`git grep` finds only docstring mentions in `LowerMainDefs` and the umbrella); it holds `lowerFirstGood_of_chart_on_band`, a proof step of no current statement (2.2), and imports `SignUncertainty.AiryEtaUnfold`, as `LowerPass2Main` also does.
  Recommendation, not done: wire it into the umbrella or retire it; the owner decides.

**Where things stand.**
- *Lower and upper `O(1)` law, every integer `(w,Q)`:* `Delta_best = c'/Lambda_V + A_opt c'^{1/3} + O(1)` two-sided, no hypothesis
  (`fixedWeightLowerBoundInput_of_problem`, `theoremC15UpperInput_probW`); the design side (Proposition V, Lemma T, Property (P),
  `Sigma_0`, `Sigma`), the fold-tip instances and Corollary 2.4(a) at every weight; T2, Theorems 2.5, 2.6, `wone:clark`(c) and
  `se:3.3` (zero and compact offsets) at every weight for the two-zero designs `(f,r) = (2,1)`; the `sr:cor` barycentre and the
  `s`-variable form of `bl:norm` for any `HermiteBiehlerData`.
- *Duality:* `ds:E` (a), (b) compact `F`, (c) at every `(w,Q)`; `ds:farkas` in the paper's form (`FarkasGeneral.ds_farkas_general`, every locally compact Hausdorff `Y`; compactness and symmetry clauses under a metrizable one-point compactification, `FarkasSubseq.ds_farkas`); `ds:primal` (`theorem_primal`) and `dsl:strip-fixed` (`FixedWeight.dsl_strip_fixed`, `Mixtures.dsl_strip_fixed_common`) at every
  fixed charge `0 < c~`, `12 S <= c~`, no strip hypothesis; Theorem LP (`ds:LP` (i)-(iii) in the dominated class `(H_{w,lambda})`, `LP/Dominated*`; `(H_w)` the corollaries `ds_LP_*_of_dom`) with `ds:cay`, `ds:cont`, `ds:mom`,
  `dsl:poly-compact`; PM-4 for common sources and mixtures at every fixed charge in range; `se:cdual` (all six declarations)
  unconditional at every fixed charge; `se:terminal-stability` (all clauses, fixed strict HB data); `dsl:one-level-clusters`
  (a), (b) and `dsl:near-opt-mass`/`dsl:D1-exact`/`dsl:d1-asym` at `(H_w)`.
- *Five-term expansion (headline 3):* all Virasoro constants are read off the outer function (`c0Star`, `gamma0`, `d2Star`). Both halves of
  `thm:spinless-expansion` are **unconditional** at Virasoro. Lower half: `spinless_lower_of_inputs` (FIVE-L; first display of `cts:lower-main`, remainder
  `-C c'^{-1}`; its `c`-centred display is `spinless_expansion_physical`). Upper half: `five_term_upper_vir_uncond` (FIVE-U, `UpperFiveTermVir`; remainder `+C c'^{-1} log c'`), built from
  the proved contracts E0-E10 and assemblies A1-A5 at one common parameter (`UpperFinalUncond.upperAssemblyConclusion` instantiates `UpperMainInputs`). `spinless_expansion` combines them
  (Lean's `c` is the paper's `c'`; the `c`-centred form, `c = c' + 1`, is `UpperFiveTermPhysical.spinless_expansion_physical`). Done at every `FixedWeightProblem` (FIVE-W: `UpperGWUncond.five_term_upper_gw_uncond`, `generalWeight_ctu_five_lower`).
- *Spin (headline 1):* SPIN-F complete (`spinS3` unconditional); eight `sd:*` labels done; `sd:spinmoment` (Theorem SD-AG since QIprojects PR 316) partial: its `k = 2` moment clause is SPIN-M; `sd:R` done (`Spin/SpinDRPaper.sd_R_paper`: the Airy law of the dimension marginals, every `sr:cor` conclusion for them, the concentration clause with the rates at the Liouville optimum, and the near-optimality premise for the quadrant and the integer-spin cone, the latter under the SPIN-Z certificate hypotheses);
  all fourteen `s4:*` results proved (`spinS4_4_4`, `spinS4` unconditional); integer spin (SPIN-Z): `SpinZEnclosures`, the sandwich `isl_main_of_lower`, `isl_main_Abar_of_lower`, `isl_finite_a_of_lower`, `P_4` identities; Bromwich `eq:H8`-`H11`; route 2.2 Part A densities and dominance `eq:L4`-`L12`, `eq:F20`, the Narain measure `B` with `B_eff`, `spinZ_L11_L12_narain`; Part L complete (`Spin/SPINZ_PARTL_PLAN.md`): `SpinZLowerBound`, `SpinZSlackL8` and Corollary L.8a are proved from the two enclosure structures `SpinZAuxEnclosure` and `SpinZEnclosures`, with the downstream `_of_enclosures` results of `Spin/SpinZL8Corollaries`);
  integrality: INT-T tools including `int:repair` and `int:sonine` at integer weights (`hankel_repair`, `hankelSonine_inv`), INT-4 at
  `(H_w)`, `int:atom` unconditional.
- *Mixtures (headline 4):* PM-0, PM-1, PM-2 to stated scopes (partial), PM-4 done at every fixed charge in range; `pmix:o1` two-sided for every common source (`pmix_o1_common`) with the component comparison (`pmix_o1_component_comparison_unconditional`); PM-2 consumer ports and `pmix:rigidity` (a), and (b) at zero offset (`src_sigma_unconditional`, `src_two_level_exclusion`, `src_theorem_two_six`); `pmix:liminf` conditional on component `c_0^*` lower bounds (`pmix_liminf_of_component_c0`); PM-0b done (`pmix_jets_common`, `pmix_jensen_full`); FT-CC done with its Hankel-prescribed and fixed-weight instances (`hankelPrescribed_chartCompactness`,
  `fixedWeight_chartCompactness`); the HB path is done for `CommonSource` and finite mixtures in the original parameter (PM-S0: `CommonSource.ofCriterion`; PM-3A: `abstract_recovery`; PM-3R: `src_hb_threshold`; INT-2HB: `int_hb_reserve_*`; HB1: `gt_hb_levels`, `dsl:hb-clusters`, `dsl:hb-mass`; `int:hb-integer`: `int_hb_integer_gap`), with the open clauses listed under Best next steps; `pmix:main` and `pmix:dominated` are assembled in `Mixtures/PmixComplete` (`pmix_main_complete`, `pmix_dominated_complete`; omissions in Best next steps item 2); `shellReduction_littleO` is the `o(d^{1/3})` shell reduction at all levels; Paper I's `O(1)` `shellReduction_proved` (and `hbMultilevelLower_proved`, `hbConstruction_proved`, `hankelAttainment_proved`, `hankelExactOrigin_proved`) is unconditional.

**Counts** (recounted from Appendix A by script). 267 stated results (label rows; several labels on one result are one row). State on `master`:
**193 done, 38 partial, 4 planned, 7 not planned, 25 recalled from Paper I** (24 in `recalled_paper1.tex`, mapped in 7.10, and
`dsl:compact-mass`). Appendix A has every label. Changes since `0932a6c6f`: `int:main` partial -> done (`Integrality/IntMainSrc`, `IntMainClusters{,Mixture}`: the sharp gap at every scope, Airy rigidity and the cluster clauses of the integer optimisers); `pmix:floor-criterion`, `pmix:jets` partial -> done (`Mixtures/Dominated*`, general signed `lambda`); `gt:2.4` (aliases `gt:2.5`, `gt:2.6`) partial -> done (`TwoLevel/CorollaryTwoFourComplete`, `Mixtures/SourceClarkComplete`, `Mixtures/MixtureClarkComplete`); `n1:T5`, `n1:T3` partial -> done (`Summary/N1FixedWeightSummaryFull`; `gt:hb` (1) at every `FixedWeightProblem`, `Summary/GtHbOneFixedWeight`; `gt:hb` itself stays partial for mixtures); `sd:R` partial -> done (`Spin/SpinDRPaper.sd_R_paper`; the premise for the integer-spin cone rests on the SPIN-Z certificate hypotheses, owner counting rule); `ds:LP` partial -> done (all clauses in `(H_{w,lambda})`, `LP/Dominated*`; `dsl:reserve` stays partial); `ctu:common-functional` partial -> done (`JetsEndpointI.ctu_common_functional`); `cts:involution` partial -> done (`CtsInvolutionStatement.cts_involution`, clause (2) in the paper's `b`-form `CtsInvolutionB.cts_involution_paper`); `rem:corL` partial -> done (`corL_virasoro_complete`); `rig:R` partial -> done (quantitative rates at `(H_w)`, `CommonSource`, dominated sources and positive mixtures: `Rigidity/QuantRigidityRates.rig_R_rates`, `QuantRigidityRatesSrc.rig_R_rates_{src,dominated}`, `QuantRigidityRatesMixture.rig_R_rates_mixture`); `ds:primal` partial -> done (all clauses, class `(H_{w,lambda})`: `Duality/Primal/Dominated*`, `PrimalFull`); `ut:IIF`, `ut:I`, `ut:III`, `ut:Vac`, `ut:ideal` partial -> done (`Upper/FiniteReal`, general `(f, r)` designs and `m`-zero ideal windows at every `FixedWeightProblem`; `c`-dependent data through `Diagonal`); `sr:cor` partial -> done (all clauses; the quoted decimals other than `c_*` are script-checked numerics, outside the Lean count); `ds:farkas` partial -> done (`Duality/FarkasGeneral.ds_farkas_general`: the existence clause for a locally compact Hausdorff `Y` that is not second countable); `dsl:strip-fixed` partial -> done (`dsl_strip_fixed`, `dsl_strip_fixed_common`); `ds:E1` partial -> done (`Duality/CorollaryE1Atomic.ds_E1`, `Mixtures/CorollaryE1`); `ctu:tip-kernel` partial -> done (`CtuTipKernelMomentK1`, `CtuT3*`: the `K_1` cut and the `t`-chart finite part); `ctu:piece4` partial -> done (`CtuPiece4Statement.ctu_piece4`; the paper's "normalised outer function" is by definition the strip transform `GA4`, and its remark that the integrals are elementary at `mu = k/2` is not a formal claim; the four tabulated values are proved); `sr:single-level` partial -> done (all clauses at `(H_w)`, `CommonSource`, dominated sources and positive mixtures, including the position rate of (a): `Rigidity/QuantRigidityRates{,Src,Mixture}`); `s4:5.2`, restated in PRs 333-336 with an asymmetric interval and the full Langer diameter, stays done (`spinS4_5_2_general`, `spinS4_5_2_diameter`, `spinS4_5_2_closedChart`, `spinS4_5_2_window`); `int:cont-spin` planned -> done (INT-7); SPIN-Z: `spinnotes:L0a`, `L0b`, `L3` planned -> done, fifteen further SPIN-Z labels planned -> partial (from the enclosure structures); `spinnotes:K3` left the paper (now in the note
`notes/tex/spinning_integer_alternative_proofs.tex`); new `sd:spinmoment`, `spinnotes:L3a`, `spinnotes:L8a` (planned); `ctu:jets` planned ->
done (PM-0b and `CtuJetsFull.ctu_jets`: (a), (b), (c) at every `w >= 1` and `JetAmplitude A`); FIVE-L: `ctl:pass2`, `ctl:freeze` planned -> done; `cts:rosc-uncond`,
`cts:boas`, `cts:cauchy-dual` planned -> partial; FIVE-U: `cts:upper-design`, `cts:regionII-floor`, `cts:shifted-langer`, `cts:upper-vac` planned -> partial; HB path: `dsl:hb-clusters`, `dsl:hb-mass`, `int:hb-integer`,
`sr:single-level`, `pmix:dominated` planned -> partial; `sd:spinmoment` done -> partial (its Appendix row now agrees with its text). FIVE-U item 0: `thm:spinless-expansion` and `cts:lower-main` partial -> done. FIVE-W: `ctu:main`, `thm:fixed-weight-expansion` planned -> done, `ctu:O1` partial -> done (`ctu_main_gw_uncond`, `ctu_O1_gw`); `ctu:strip` planned -> done (`CtuStripStatement.ctu_strip`); `ctu:weight` planned -> done (`CtuWeightStatement.ctu_weight`: general signed measure, error `C/(c^2 x^2)`, locally holomorphic clause); `ctu:tip-window` partial -> done (`CtuTipWindowStatement.ctu_tip_window`: the Stieltjes identity, the `∂_yφ` bound and the first-moment comparison of (4) added); `ctu:table` (the `c`-centred columns are not formalised), `ctu:tip-kernel` (standalone partial statement `CtuTipKernelStatement.ctu_tip_kernel`; missing clauses are in their docstrings) and `ctu:piece4` (the stated values `tau1_half` ... `tau3_three` and the general-`mu` expansion `ctu_piece4`; uniqueness of the outer function not stated) planned -> partial. SPIN-Z (owner decision 2026-12-07: a label whose only missing input is an explicit certificate hypothesis counts as done, see the counting note under `sr:cor`): `spinnotes:K2`, `K4`, `K4a`, `L1`, `L2`, `L3a`, `L4`-`L8`, `L8a` and `isl:main` partial -> done (`Spin/SpinZPaper`: `spinZ_L4_paper`, `spinZ_K4a_paper`, `isl_main_paper`; `isl_finite_paper` for `isl:finite`, done in the paper's derivative form by `isl_finite_derivative`), `spinnotes:K1` partial -> done (`Spin/SpinZK1Paper.spinZ_K1_paper`, under its hypothesis `K1PosHyp` = the field `k1_pos`; the literal `S*_slit` of `eq:K15` is `Spin/SpinZK1Literal.p4SlitSstar`), `spinnotes:L9` (a statement about a verification script) planned -> not planned. Non-atomic `lambda` (route step 5): `int:hb-reserve`, `int:strict-weak`, `int:hb-integer`, `pmix:weight` partial -> done (`ShiftSource` is measure-backed, so every `CommonSource` theorem holds for a signed Borel `lambda`; `mixture_T_weak_eq_T_V`, `Mixtures/WeightAxioms`).

*Counting rule.* A label moves only when its row says so and its whole statement changes class. A general-`m` or general-factor
part still open, a statement proved in a different variable, or one proved under a hypothesis the paper omits keeps it partial or
planned; a proved proof step that is not part of the statement moves nothing (
`ctl:dyadic` exponent bookkeeping and top-scale moments, `lowerFirstGood_of_chart_on_band`). Calls that need the rule spelled out:
- *Partial, proved at Virasoro, part not formalised (FIVE-U):* `cts:transfer` (`spinless_expansion`, both inequalities; `thm:spinless-expansion` itself is done, its `c`-centred form is `spinless_expansion_physical`);
  `cts:upper-design`, `cts:regionII-floor`, `cts:shifted-langer`, `cts:upper-vac` (C11-C14 for the concrete comb at Virasoro through E0-E10 and A1-A5; the general-`(delta,d,N_0,eta_k)` clauses only where a later package used them, positivity stated as `>= 0`; no separate statement per clause).
- *Partial, proved at Virasoro, part not formalised (FIVE-L):* `cts:rosc-uncond` ((4) `virasoro_combined` and the good-circle clause of (1) via `lowerPass2_of_chart`;
  the other clauses are not separate statements in Lean); `cts:boas` (as the lower-band bound `virasoro_lowerBand_lower_bound`);
  `cts:cauchy-dual` ((1) `virasoroChart_holds`, with `cts:Kedge-signed`, `cts:Kedge-outer`, `cts:dual-id`, `cts:D-orth` as
  `virasoro_kedge_signed`, `virasoro_kedge_outer_of_delta`, `virasoro_dual_id`, `virasoro_D_orth`; (2) not formalised).
- *Partial, special case or weaker form:* `spinnotes:S1` (the `T`-invariance remark of (a) omitted); `dsl:reserve` (the `d = 2` swap-invariant form
  `dslReserve` only; general `d` not formalised); `cts:smooth-env` (all three parts at Virasoro; stated for general `(w,Q)` outer functions);
  `cts:edge-hankel` ((1) and (2) at Virasoro via `LowerEdgeHankel` and `LowerEdgeAsymp`; `G` is the defined Hankel integral);
  `bl:norm` (`u`- and `s`-variable; node data a hypothesis at general `(P,Q)`);
  `pmix:smooth` (coefficient `1/2` for the paper's `3/8`); `pmix:vac` (`(1,0)`, `(2,1)`, one-sided limit); `pmix:punif`,
  `pmix:ramped`, `pmix:o1`, `pmix:crossing` ((b) at general signed `lambda`; no discrete `AdmissibleSpectrum` wrapper), `int:repair`, `int:sonine` (integer weights `w >= 1`;
  Lean's constants differ from the paper's), `int:obstr` ((a) at `(H_w)`, for `FloorData`/`CommonSource` sources, finite mixtures and every `DominatedSource` (`int_obstr_a_dom`); (b) partial in INT-S), `se:3.3`, `sr:cor` (every clause except the decimals `0.20705` and `R_n = 0.9744, ...`; `c_* = 0.118326` and `R_n -> 1` are done; see SR below), 
  `dsl:one-level-clusters`, `dsl:near-opt-mass` (`(H_w)`, `CommonSource` (signed Borel `lambda` with `FloorData`) and rebased mixtures; the `c_0^*` form of `dsl:d1-asym` for sources not formalised), `pmix:rigidity` ((a)-(c) for `CommonSource` and positive mixtures; open only the shrinking-window remark of `pmix:D1`), `sr:single-level` (all clauses at `CommonSource`, dominated sources and positive mixtures with `b = T_V - T_*`, and `b = c_0^*` at `(H_w)`; the position rate `u(t_k^*) = a_k + O(c^{-1/18}(log c)^{1/6})` of (a) is `Rigidity/QuantRigidityRates{,Src,Mixture}.sr_single_level_position_rate{,_src,_dominated,_mixture}`), `dsl:hb-clusters`, `dsl:hb-mass` (`CommonSource` and fixed weight at every strict level), `pmix:dominated` (Laplace-positive signed Borel `lambda` through `CommonSource.ofCriterion`; clauses (a)-(c) are in Lean as `pmix_dominated_complete`; open only the shrinking-window remark of `pmix:D1`, which (c) inherits from `pmix:rigidity`(a)), `sr:P`,
  `sr:Sigma0`, `sr:Sigma`, `ctu:O1` (the missing part is named
  in each row).
- *Planned although Lean has a related object or step:* `ctl:dyadic` (exponent bookkeeping, Markov selection
  and the top-scale moments `virasoro_top_moments`; the multiscale bootstrap is off the headline path).
- *Done although proved in a different form:* `cts:langer` (`lowerLangerPhase_holds` links the chart to the comb phase on the real
  band); `cts:main` (Virasoro data; the decimal `-0.0713...` is numerical); `cts:tip-shared` (every part, `cts:BC-id` under the
  corrected TeX hypotheses).
- *Recalled, with a Paper II Lean proof of the case used:* `dsl:compact-mass` (recalled from Paper I `lem:qual-compact`, which is
  in Lean as `Analysis.qual_compact`; Paper II's `compact_negative_mass` is the uniform-convergence case used by
  `dual_spectrum_limit.tex`).

## 0. Vocabulary

- **State.** *done*: the paper's statement, in the paper's scope, is a Lean theorem with pinned axioms. *partial*: Lean proves a
  special case (Virasoro, integer `w`, `w = 1`, two-level `F = {t_1}`, ...) or part of the statement, or proves it modulo a named
  hypothesis; the row says which. *planned*: a work package owns it. *not planned*: reason given.
- **Proved modulo X**: the theorem has hypothesis X (a structure or `Prop`) that is not itself proved on `master`. **Stated**: a
  definition or statement exists without proof. These words are used in that sense only.
- **Size** (lines of Lean): S < 500, M 500-2000, L > 2000. Calibration in Appendix B.
- **`(H_w)`**: integer weight `w >= 1`, null factor `Q = prod (1 - q^{mu_l})`, `mu_l > 0` (Lean `FixedWeightProblem`);
  `(H_{w,mix})`: positive finite mixtures of shifted products; `(H_{w,lambda})`: uniformly dominated thermal sources
  (`pmix:dominated`). Lean `ShiftSource` with `FloorData` (`CommonSource`, PM-0) is the dominated class for a compactly supported
  signed Borel measure `lambda` (`ShiftSource` is measure-backed; atoms are `ShiftSource.ofAtoms`).

External Lean code that may serve both papers: `FormalResearch/CFT_REUSE.md`.

## 1. The four headline results

The introduction of `airy_scale_core.tex` states four results. Rows are ordered by critical-path length, longest first ("#" is
the paper's number). Package details are in section 2.

| # | headline (paper) | Lean today, compared with the paper | path from master |
|---|---|---|---|
| **3** | **Five-term expansion** `thm:fixed-weight-expansion`, `thm:spinless-expansion`: `Delta_best = c'/Lambda_V + A_opt c'^{1/3} + c_0^* + c_1^Langer c'^{-1/3} + d_2^* c'^{-2/3} + E`, `-C_- c'^{-1} <= E <= C_+ c'^{-1} log c'` | **Weaker.** `O(1)` law at every `(w,Q)`. The Virasoro expansion is complete and unconditional: constants (FIVE-0), lower half (FIVE-L: `spinless_lower_of_inputs`, first display of `cts:lower-main`), upper half (FIVE-U: `five_term_upper_vir_uncond`), combined in `spinless_expansion` (the `c`-centred replacements are not stated). Done at every `(w,Q)` (FIVE-W, unconditional) | done (FIVE-W) |
| **2** | **Extremal spectrum**: attainment and atomicity (`ds:primal`), Airy clusters (`sr:Sigma`, `sr:cor`, `sr:single-level`), Clark curve (`gt:2.1`, `gt:2.4`-`gt:2.6`) | **Weaker or special.** `Sigma_0`, `Sigma` for the extremal measures at every weight; the vague limit `mu_j -> mu_A` and `sr:cor` for every crossing sequence satisfying `Gap` at every weight (`Mixtures/SigmaGapFixedWeight`: `sr_Sigma_gap_fixedWeight`, `sr_cor_gap_fixedWeight`); `gt:2.1` matches; `gt:2.4`-`gt:2.6` (Clark portmanteau, higher-level clustering and the `tau_j` asymptotics) complete at every `FixedWeightProblem`, for `CommonSource` and for positive finite mixtures (`TwoLevel/ClarkClustering`, `TwoLevel/CorollaryTwoFourComplete`, `Mixtures/SourceClarkComplete`, `Mixtures/MixtureClarkComplete`); `ut:T2`, `wone:clark`(c) at every weight for two-zero designs; `ds:E` done; `ds:primal` and `dsl:strip-fixed`(a) at every fixed charge `12 S <= c~`; `sr:cor` cluster masses (closed and open windows), positions (with the linear `O(r)` rate), heavy atoms, barycentre, single-level ratios `R_n` and the degeneracy asymptotics `sr:eD1`; `se:3.1` both assertions; `se:cdual` and `se:terminal-stability` (multilevel) done; `dsl:one-level-clusters` and `dsl:near-opt-mass` at `(H_w)`; `dsl:hb-clusters`, `dsl:hb-mass` for common sources and fixed weight at every strict level; `sr:single-level` for common sources and positive mixtures with `b = T_V - T_*`, and at `(H_w)` with `b = c_0^*` (`FiveTerm/SingleLevelC0Star`) | PA2 rest (mixture forms; the source forms hold at non-atomic `lambda` since `ShiftSource` carries a signed Borel measure) |
| **4** | **Universality across chiral algebras**: fixed weight (`n1:T5`), `N = 1` (`n1:T3`), positive mixtures (`pmix:main`), prescribed HB levels (`gt:hb`) | **Partly.** `n1:T5`, `n1:T3` done at `(H_w)` (`Summary/N1FixedWeightSummaryFull`), `gt:hb` (1) at every `FixedWeightProblem` (`Summary/GtHbOneFixedWeight`); `O(1)` law and duality at every `(w,Q)`, `N = 1`; PM-4 duality for sources and mixtures; `bl:norm` for any `HermiteBiehlerData` (`hb_blnorm`, `hb_blnorm_s`); stability slopes (`se:3.1`, `se:terminal-stability`); `pmix:o1` two-sided for every common source with the component comparison; mixtures PM-0..PM-2 partial, with PM-0b (jets at general amplitude, `pmix_jets_common`, unconditional `pmix_jensen_full`); `pmix:main` clauses (1)-(5) for every positive finite mixture at the original parameter (`pmix_main_complete`) and `pmix:dominated` (a)-(c) for every Laplace-positive signed source (`pmix_dominated_complete`), with the quantitative Theorem R and cluster-position rates (`rig_R_rates_{mixture,dominated}`, `sr_single_level_position_rate_{mixture,dominated}`); `pmix:rigidity` (a)-(c) for `CommonSource` and finite mixtures, except the shrinking-window refinement of `pmix:D1`; the HB path PM-S0 (atomic), PM-3A, PM-3R, INT-2HB, HB1 (`gt_hb_levels`, `ftlfw_hb_commonSource`) at every strict level; FT-CC with its Hankel-prescribed and fixed-weight instances; FT-H4b (`ft_C5c` conditional on `FTH4b D X` at general `D : ShellHBData`, `fwH4bW` unconditional at every integer weight for `ShellHBData.airy` only). Five-term, general HB levels: none | none beyond the omissions listed in Best next steps item 2 (the `pmix:D1` shrinking-window remark and `C_vac > 0` in `wone:ftlfw`); the PM-5 assembly is done (`pmix_main_complete`, `pmix_dominated_complete`); `pmix:liminf` done (`pmix_liminf_unconditional`); five-term at `(w,Q)` is FIVE-W (done) |
| **1** | **Spin does not help**: continuous spin (`s4:S4`, `spinnotes:S3`, `sd:R`, `sd:spinmoment`), integer spin (`isl:main`, `spinnotes:L8a`), finite-order programmes (`isl:finite`); integrality shifts the spinless optimum exponentially little (`int:main`) and by `O(log c')` with continuous spin (`int:cont-spin`) | **Partly.** `spinnotes:S3` unconditional (`spinS3`: `(c-1)/Lambda_V - C (c-1)^{1/3} log(c-1)^{2/3} <= Delta_L <= Delta_spin <= Delta_best <= (c-1)/Lambda_V + A_opt (c-1)^{1/3} + C_+`); `sd:*` done except `sd:spinmoment` (`sd:R` done: `sd_R_paper`, with the near-optimality premise for the integer-spin cone under the SPIN-Z certificate hypotheses); `s4:S4` and all `s4:*` unconditional (`spinS4`); `int:obstr`(a), `int:atom` unconditional (with `int:repair`, `int:sonine` at integer weights); INT-2 at `(H_w)`, `m_0 = 1` (`int:reserve`, `int:reserve-var` done); `int:hb-reserve` at every strict HB level and the `int:hb-integer` gap for `CommonSource` and finite mixtures (INT-2HB, INT-3; `int:hb-reserve`, `int:strict-weak` done); INT-S: `int:axis-trace`, `int:cheb2d-explicit` done, `int:cos2d-repair`, `int:obstr`(b) partial. `sd:spinmoment` (SD-AG) partial: the second moment, unconditional (`spinMoment_vagueLimit`, `spinMoment_cluster_ratio_tendsto`; steps `spinMoment_endpoint_tendsto`, `spinMoment_pair`); the joint Gaussian law and higher moments are not planned for now. Integer spin: `isl:main` (`isl_main_paper`), `spinnotes:K2`, `K4`, `K4a`, `L1`-`L8`, `L8a` are done, with the enclosure certificates as the explicit hypotheses `SpinZAuxEnclosure`, `SpinZEnclosures` (`Spin/SpinZPaper`, `Spin/SpinZL8Corollaries`, `Spin/SpinZL8a*`; counting rule under `sr:cor`); `spinnotes:K1` is done (`spinZ_K1_paper`, `Spin/SpinZK1Paper`: K.1(1)-(4) with the literal `S*_slit` of `eq:K15` and the cap equivalence `L ~ R`, under `K1PosHyp` = `k1_pos`); `isl:finite` done (`Spin/SpinZDerivFinite.isl_finite_derivative`, derivative-functional `Delta_P`); `int:cont-spin`: done (INT-7); `int:main` done: the gap bound (`int_main_gap`, `int_main_gap_src`, `_dominated`, `_mixture`), the five-term corollary, Airy rigidity of the integer optimisers and the cluster-mass and `e^{-alpha n}` concentration clauses at `(H_w)`, for every `CommonSource`, dominated source and positive finite mixture (`Integrality/IntMain*`, `IntMainSrc`, `IntMainClusters{,Mixture}`) | none on this headline beyond the certificate hypotheses |

### 1.1 Next steps per headline, smallest first

Each step names its inputs. "Check" marks a question to settle before writing Lean.

**Headline 3 (five-term).** Both sides of the spinless expansion are done at Virasoro (FIVE-L and FIVE-U, section 2.2) and at every general weight (FIVE-W: `UpperGWUncond.ctu_main_gw_uncond`, unconditional). The `c`-centred columns of `ctu:table` are formalised (`FiveTerm/CtuTableCentred`). The wiring of `ctu_main_gw_uncond` into the consumers is done: `sr:single-level` with `b = c_0^*`, the `int:main` five-term corollary, `pmix:main` liminf (`FiveTerm/SingleLevelC0Star`, `FiveTerm/IntMainFiveTerm`, `Mixtures/PmixMain`).
1. *FIVE-W (done; design `FiveTerm/FIVEW_DESIGN.md`).* Both halves of `ctu:five`/`ctu:main` are proved at general weight for every `FixedWeightProblem`: lower half `generalWeight_ctu_five_lower` (no sign hypothesis), upper half and the two-sided statement `UpperGWUncond.five_term_upper_gw_uncond`, `ctu_main_gw_uncond`, with `ctu:O1` (`CtuO1GW.ctu_O1_gw`) and the `ctu:table` closed forms (`CtuTable*`). The upper half is the FIVE-U chain generalised in place over `UpperDatum` (outer strip, E0-E10, A1-A5 as `gw_*`, the datum assembly `UpperAssemblyGW`, the vacuum estimate `UpperA5WindowGW.gw_c14_vacuum`); the Virasoro chain is kept only where its hypotheses are the Virasoro `E`-statements that `UpperFinalAssembly` consumes (`UpperA5WindowOf.c14_window_of`, `UpperA5FPFinal2`). No hidden Virasoro-only hypothesis was found in E7, A4 or A5. Open in FIVE-W: only the optional `c`-centred columns of `ctu:table` (`B_0^*`, `d_{2,c}^*`). Clauses of other lanes that list FIVE-W as a dependency need the wiring of `ctu_main_gw_uncond`, not new FIVE-W mathematics.
2. *INT-7:* done (Best next steps, item 3). The HB leading levels, rigidity and the integer gap (`abstract_recovery`, `src_hb_threshold`,
   `rig_R2_full_src`, `gt_hb_levels`, `int_hb_integer_gap`) are proved without FIVE-W; `int:hb-integer` was proved by the Chebyshev-U kernel route (`Integrality/ChebUKernel`, `HBSiteRepair.site_defect_repair`,
   `HBRoundMeasure.hb_round_measure`, `Atom.int_atom_lam`), section 2.1 INT-3.

**Headline 2 (extremal spectrum).**
1. *PA2 rest (M-L):* `dsl:one-level-clusters` (a), (b) and `dsl:near-opt-mass`/`dsl:D1-exact`/`dsl:d1-asym` are in Lean for `(H_w)` only
   (`one_level_clusters`, `one_level_near_opt_mass`); mixture and dominated cases not ported. `b_n = T_V - T_*` is proved `O(1)`, not
   identified with `c_0^*(w,Q)` at `(H_w)` by `FiveTerm/SingleLevelC0Star` (`T_V_sub_TStar_tendsto`, `one_level_d1_asym_c0`, `one_level_near_opt_mass_c0`: `sr:ed1-asym` with `b = c_0^*`); mixtures and dominated sources keep `b = T_opt - T_*`, as in the paper. HB forms need PM-3R.
2. *Residual PA1 items:* none for `dsl:strip-fixed` (done: evenness, the real-analytic extension and (b) are in `Primal/StripAnalytic`, `Primal/StripFixedThresholds`, `Mixtures/StripFixed`); local-holomorphic convergence of `G_j` is `exists_montel_limit` (`Primal/StripLimit`).

**Headline 4 (universality).**
1. *`pmix:liminf` (M):* `pmix_o1_common` is the two-sided law for every common source and weakly feasible `T`; the component comparison
   is `pmix_o1_component_comparison_unconditional` (`0 < c`, `12 Smax <= c`; `pmix_o1_component_strict_gt` is a Lean addition) and
   `pmix_liminf_of_component_c0` gives `pmix:liminf` from component lower bounds `hcomp`; **done**: `pmix_liminf_unconditional` (`GeneralWeight/Main`) supplies them as
   `c_0^*(w,Q_i)` from the general-weight weak lower bound `generalWeight_T_weak_c0_lower` (mesoscopic-circle route, `GeneralWeight/GW_ROUTE.md`). PM-0b no longer blocks it. `ft_commonSource_twoEdge` is the one-level case
   `(P,Q) = (1,0)` of `wone:ftlfw` with zero vacuum slack; the slack form of `wone:ftlfw` does not give the signed-source lower half
   directly (`V_src/V_{Q_0}` need not be monotone), so the lower half reruns the fixed-weight chain over `CommonSource`.
   *Route note:* `pmix:liminf` consumes exactly the general-weight weak lower bound `T_weak >= T_* + c0*(w,Q) - o(1)` (FIVE-W at
   general weight), not the upper expansion or `gamma_0`; the FIVE-L phase theorem (`lowerPhase_virasoro`) works on weakly feasible tests, so export that consequence directly.
2. *PM-0b remainder: done* (`Mixtures/Jets{Concavity,PoissonForm,PoissonJets,RegDetuning,RegDetuningBridge,RegSmooth}`: `ctu:jets` (a) Poisson form and `z^2` coefficient, `ctu:common-functional` two-sided `D_eps` and smoothness at `z = 1`, strict concavity of `j(w,A)`). Not formalised: the Hessian formula (a separate clause) and `1 + sqrt2 < cosh(pi/2)`.
3. *`pmix:rigidity` rest:* (b) and (c) for mixtures **done** (original-chart vague limit `mix_hb_vagueLimit`, exclusion above `A_2^*` `mix_two_level_exclusion`, Clark vague limit `mix_theorem_two_six`; `RebaseAffine` discharges the local finiteness of `rebase_vague_iff`). `pmix:D1` **done** (`MixtureD1.pmix_D1`; the shrinking-window refinement is not formalised).
4. *PM-S0, PM-3A, PM-3R, INT-2HB, HB1: done* for `CommonSource` (signed Borel `lambda`) and, for the thresholds, occupancy and reserve, finite mixtures in the original parameter (section 2.1). Nothing is open here (the original-chart vague limit, the exclusion above `A_2^*` and the vague limit of clause (4) for mixtures are done). Lemma WR (`lemma_WR`) is stated for the HB levels only (general real-entire `N`
   not stated; integrability of the tests is a hypothesis, which PM-3A discharges).
5. *PM-5 assembly:* Best next steps, item 2.

**Headline 1 (spin, integrality).**
1. *INT-2 at `(H_w)`, `m_0 = 1` (done: `Integrality/Reserve{Core,Measure,Sharp,SharpHelpers}`; reviewed scope in 7.8):* `int:reserve`, `int:res-bound`,
   `int:res-meas`, `int:reserve-var`. `int:hb-reserve` at every strict HB level, prescribed sites and general `kappa_N`, `p_N` is INT-2HB (done for `CommonSource` and finite mixtures, section 2.1); the direct reserve proof needs only PM-3R vague convergence, `ds:primal`,
   `bl:norm` and `int:reserve-var` (`ut:ideal` at general `m` is in `Upper/FiniteReal` but not yet used there; no repair comb). Remaining: none for `int:hb-reserve`; `int:strict-weak` is `int_strict_weak` at `(H_w)`, `src_T_weak_eq_T_V` for `CommonSource` and `mixture_T_weak_eq_T_V` for mixtures.
2. *INT-3 `int:main` (done):* the gap bound `0 <= T_V - T_Z <= C c^{17/6} (log c)^{-2} exp(-L(xi_*) c - Gamma_* c^{1/3})` with the paper's quadratic floor `640(M+1)^2` (`cheb_filtered`) holds at `(H_w)` (`Integrality/IntMain*`: `int_main_gap`), for every `CommonSource` (`int_main_gap_src`), every Laplace-positive signed source (`int_main_gap_dominated`) and every positive finite mixture in the original parameter (`int_main_gap_mixture`) (`Integrality/IntMainSrc`). The five-term corollary at `(H_w)` is `FiveTerm/IntMainFiveTerm` (`int_main_five_term`, `int_main_gap_all_orders`, `int_optimiser_first_cluster_c0`). The corollary clauses are the canonical Airy case `m_0 = 1` of `int:hb-integer` (`ShellHBData.airy`, `B_n = T_V`, no prescribed site): `Integrality/IntMainClusters` (`int_main_clusters_src`, `_fixedWeight`, `_dominated`, and the real-atom form `int_main_cluster_mass_equiv_src`: positions `t*_{k,n}` of the real optimum, integer window mass `~` real atom mass in every fixed isolating window and in `|t - t*_{k,n}| <= e^{-alpha n}`, `alpha < L(xi_*)` for `k = 1`, `alpha < L(xi_*)/2` for `k > 1`; `int_main_rigidity_src`, `_fixedWeight`, `_dominated`: `sr:Sigma`/`pmix:rigidity`(a) for the integer optimisers) and `Integrality/IntMainClustersMixture` (`int_main_clusters_mixture`, `int_main_cluster_mass_equiv_mixture`, `int_main_rigidity_mixture`). Nothing is open for `int:main`.
3. *INT-4 (a) for sources and mixtures:* done (`Integrality/IntegerObstructionSrc`). Optional: rederive the fixed-weight `int_obstr_a` from `int_obstr_a_floor` (needs an `AdmissibleCrossingMeasure prob` <-> `SourceCrossingMeasure (ShiftSource.ofProblem prob)` equivalence), removing the parallel proof.
4. *SPIN-Z:* the analytic part is complete (section 2.1, row SPIN-Z); what remains is discharging `SpinZAuxEnclosure` and `SpinZEnclosures` by kernel-checked certificates. `int:cont-spin` (INT-7) is done (Best next steps, item 3). SD-AG beyond SPIN-M stays below integer
   spin and the five-term work; when taken up: radial Fourier parity via `(I +- F)/2` on the radial subspace, Gaussian span from
   `Crossing/MehlerOddClosure`, cutoff removal factored out of `FoldTip/WindowPairing` (keep the `SeqDesign` wrapper), Gaussian
   identification by the order-`2r-1` Taylor remainder of `exp(itx)` and characteristic-function uniqueness (no Carleman).

## 2. Work packages

### 2.1 Open packages

Listed by headline. "Needs" names packages or labels whose Lean is not yet sufficient; done inputs are named where useful.

**FIVE-W** (headline 3; XL; `ctu:main`, `ctu:O1`, `ctu:table` done). Closes `ctu:main`, `ctu:O1` (`c_0^*(w,Q)` clauses), `ctu:table`, `ctu:weight`, `ctu:strip`, `ctu:tip-window`, `ctu:tip-kernel`, `thm:fixed-weight-expansion`. **Done.** Route: FIVE-L and FIVE-U generalised in place over `OuterStripDatum ⊂ OuterTipDatum ⊂ UpperDatum` (with `TipThermalDatum` as a separate argument); lower half `generalWeight_ctu_five_lower`; upper half and two-sided `ctu:main` `UpperGWUncond.five_term_upper_gw_uncond`, `ctu_main_gw_uncond`; `ctu:O1`, `ctu:table` (U13). Package record, what was retired and what stayed as the Virasoro interface: `FiveTerm/FIVEW_DESIGN.md`.

**PA2** (headlines 2, 4; L). *Done:* `dsl:one-level-clusters` (a), (b) and `dsl:near-opt-mass`/`dsl:D1-exact` at `(H_w)`
(`one_level_clusters`, `one_level_near_opt_mass`) and for `CommonSource` and rebased mixtures (`Mixtures/SourceOneLevelClusters`,
`SourceNearOptMass`, `SourceNearOptVague`: `src_one_level_clusters`, `src_one_level_near_opt_mass`,
`mixture_one_level_near_opt_mass_rebased`, on `hb_blnorm_src`); the fixed-weight and source mass arguments share one proof
(`HbMassWindowMoments`, `OneLevelMass`). `sr:single-level` for `CommonSource` without `c_0^*` (`Mixtures/SingleLevelSrc`: `sr_single_level_src_a`, `sr_single_level_src_b`, `sr_single_level_src_b_asym` with the explicit offset `b = T_V - T_*`). Positive finite mixtures in the original parameter (`Mixtures/SingleLevelMixture`: `sr_single_level_mixture_{a,b,asym}`, `b = T_mix - T_*`; the rebased and paper forms agree exactly, the Airy coordinate shift `uAiry(c - 12 r_min)` vs `uAiry(c)` absorbed by a sandwich). `sr:ed1-asym`/`dsl:d1-asym` with `b = c_0^*(w,Q)` at `(H_w)`: `FiveTerm/SingleLevelC0Star` (`T_V_sub_TStar_tendsto`, `one_level_d1_asym_c0` (attaining measures), `one_level_near_opt_mass_c0` (near-optimal raw mass); `ctu:O1` identifies `T_V - T_* -> c_0^*`; the `(t_2^* - t_1^*) c^{-1/3}` limit is in `one_level_clusters`). The HB forms `dsl:hb-clusters` (inactive extra sites by `ds:primal` (d)) and `dsl:hb-mass` (raw masses on the fixed window and on shrinking windows `h_n = o(1)` by Markov on the moment bounds) are done for `CommonSource` and `FixedWeightProblem` at every strict level (HB1 below); the `_nonS` double-node form of the `exp(-gamma n^{1/3})` corollary is not stated. The terminal atom at an HB node (PM-3R + `ds:primal` + `bl:norm`) is the small
subset INT-2HB needs; it does not wait for the rest of PA2.
*Route note:* the exact cluster count, spacing and ratio `d_1/(rho(T_V) J(T_V))` of `sr:single-level` do not need the `c_0^*` identification; the
exponential equivalent with `c_0^*` uses `ctu:O1` (done). Do not gate PA2 wholesale on FIVE-W.

**SLK, rest** (headlines 2, 4; S). *Node-data bridge and `bl:norm` for sources: done* (`Duality/Primal/NodeBridge`:
  `exists_node_of_site`, `exists_nodes_of_sites`; problem-independent layer `Blowup/NormLimitAbstract`, `NormLimitSAbstract` with
  `hb_blnorm`, `hb_blnorm_s` re-derived; sources `Mixtures/SourceBlnorm{,S}`: `hb_blnorm_src`, `hb_blnorm_s_src`, `*_src_sites` with
  node data from prescribed sites; `CommonSource` with `LemmaQSrcData`, atomic shifts). Remaining in SLK: constructing the prescribed sites. It feeds the PM-3R leading lower bound, so it is not part of HB1's final assembly. The
  *HB bounded-offset lower theorem* (the lower-side input of PM.12(c)): **`ftlfw_hb` proved at fixed weight** (`FixedWeightBand/HB*`: every
  `D : ShellHBData`, every `FixedWeightProblem`, bounded offsets, zero vacuum slack `C_vac = 0`; the paper allows `C_vac > 0`, open at every
  `m_0`, abstract side ready in `TwoEdgeBootstrap/WeakFeedback`). Ported to sources: `ftlfw_hb_commonSource` (`Mixtures/SourceHBMain`;
  same scope). Open: the slack form, real `w`. Originally: check what the fixed-weight and
  `CommonSource` lower-side ports give; `ft_commonSource_twoEdge` is only the canonical zero-slack bound `(P,Q) = (1,0)` and is not
  a general HB or signed-source slack theorem. Optional in-place edits: re-derive `proposition_P_general`, `lemmaQ_general_part3` as the
`eta = 0` case of `densityHyp_of_slack`; make `continuousOn_deriv_virasoroDeltaChart`, `chartUT_mem_Icc_of_between`,
`cardyNorm_pos_of_nonzero_P` and the ArcBounds `deriv_airyAiC_ofReal` public (primed copies are in `SlackFeasible`).

**W-T2w, general `m`** (coverage, not on a headline path). The transfer part is done: `Upper/FiniteReal` has `FiniteRealDesign f r n`
(`r + 2 <= 2 f`; `(f,r) = (m, m-1)` for `m` real zeros) with `lemma_IIF` (`ut:IIF`), `proposition_I` (`ut:I`), `proposition_III`
(`ut:III`), `lemma_T_FR` (`ut:T`), `proposition_V` (`ut:Vac`), `lemma_ideal_a`/`lemma_ideal_b` (`ut:ideal` at every `m >= 1`), at every
`FixedWeightProblem`; `designPropertyP_FR`/`familyFm_designTest` give `(P1)`-`(P4)` of `sr:P` for every such window, and
`proposition_V_diag`/`combDesignData_FR_diag` carry `c`-dependent designs `D c -> d_0` (the O(lambda) widths and sites of the paper).
Remaining for the general-`m` labels downstream: Remark T2.1 and, with the HB taper, `pmix:hbphase`/`pmix:hbtap` (PM-T), which no
headline needs (the 2026-11-29 audit: PM-3A/PM-3R use two-zero designs only and `int:hb-reserve` has a direct reserve proof). Not yet
done as cleanup: identification of `FiniteRealDesign 2 1 n` with `TwoLevel.TwoZeroDesign n` is `ofTwoZero`/`toTwoZero`; `MIdealDatum 2`
and `familyFm 2` are not yet identified with `TwoLevel.IdealDatum` and `twoZeroIdealApprox`.

**PM-1, rest** (headline 4; S). `pmix:liminf` is done (`pmix_liminf_unconditional`, `pmix_main_1_liminf`); optional: `pmix:ramped`
uniform in `d in [0, d_0]` (rerun `rampedBumped_positive` with `d` variable; no downstream Lean consumer needs it), the separate
`|G| <= C (1+|u|)^{-5/2} e(u)` bound of `pmix:punif` (unused downstream).

**PM-2, rest** (headline 4; M). General `(f,r)` (design side first, then a copy of `VacTwoZeroWindow/Core/VacTwoZero`, about 700
lines); the two-sided second limit (at `(2,1)` within reach: `int_{|u|>R} |W_2| -> 0` and the window limit; `pmix:rigidity` uses
only `limsup_le`); the consumer ports are done (`Mixtures/SourceRigidity`, `SourceTwoLevel`).

**PM-4** (headline 4; **done** — moved to section 2.2).

**PM-3** (headline 4; PM-3A and PM-3R done for `CommonSource`, thresholds also for finite mixtures; open clauses below). `pmix:rigidity`(c) and the rest per section 1.1; `gt:2.1` and `gt:2.4`-`gt:2.6` for mixtures are done (`Mixtures/MixtureClarkComplete`). Real-cardinal
route (2026-11-29 audit; TeX proof of PM.12(c) rewritten to match at QIprojects `main` `b4ea36af1`). Two parts:
- *PM-3A (pairings).* **Ordinary pairing done** (`Rigidity/CardinalPairing*`): `cardinal_series_pairing` (abstract `ν`: locally finite, `ν (Ioi B) = 0`, `IdealIneq` for every admissible two-zero datum) gives `∫ f_c f_d dν = ⟪c,d⟫` for all real `ℓ²` cardinal series; `cardinal_series_pairing_of_vague` for vague limits; cutoff removal `integrable_integral_le_of_idealIneq`. **PM-3A done:** `cardinal_series_weighted_sq_pairing` (`∫ (B-u) f_c^2 dν = Σ (B-a_i) c_i^2` for `Σ |a_i| c_i^2 < ∞`), `product_exactness`, `product_exactness_weighted`, WR factors (`exists_wr_factor`, `wr_split_exact`; exact WR tests `hb_simple_exact`, `hb_G_exact`, `hb_paired_exact`, all `m >= 1`), and **`abstract_recovery`** (`Rigidity/WRRecovery`: any `D : ShellHBData`, `ν` as above with `ν (hbSupport D)ᶜ = 0` gives `ν = hbQuadMeasure D`). Route as executed (block length chosen per truncation, Fatou on `(B-u)ν`): On a vague limit `mu` (support bounded above) of normalised window measures: two-zero designs
  (`twoZeroIdealApprox`, `twoSimpleZeroTransfer_src`; `IdealDatum.Adm` allows any `p`, `q < min(p,0)`, pair sites at the first `K`
  Airy zeros). Extract the cutoff-removal core of `wp_integral_le` (`SeqDesign`) for `IdealIneq` from `idealIneq_of_approx`.
  Integrability of the three moments follows by tail domination by one `W = (u-p)(u-q) P`. Letting `q -> -inf` at each fixed `p`
  gives `p d_0 - d_1 >= 0` for all real `p`, hence `d_0 = 0` and `int (k_i - k_j)^2 dmu = 2` for signed cardinals
  `k_i = Ai/(u-a_i)` (cancel off nodes, extend by continuity). Polarise with an anchor and extend the ordinary zero-sum isometry
  to all real cardinal series by a disjoint constant correction `-s/L` and Fatou on `|f_l - f_j|^2`. For finite zero-sum `f_c`,
  `u f_c = sum a_i c_i k_i` (`mul_airyCardinal`), so ordinary product exactness gives `int (B-u) f_c^2 dmu = sum (B-a_i)c_i^2`.
  Extend by the same correction (weighted cost `<= s^2 max_block w / L -> 0` by `airyZero_abs_bounds`) and Fatou; use
  `max(B-u,0)` on `mu` carried by `Iic B`, signed quadrature on volume. No weighted `lp` type or second RKHS.
  Real AS1 and weighted summability are done: `exists_airyCardinalSeries_of_sq`, `airyCardinal_coeff_weighted_hasSum`,
  `InAiryClass.mul_of_sq`, `summable_airyZ_mul_sq_iff` (`SignUncertainty/AirySquareKernel`).
  WR factors: reuse `exists_entire_div_finset` (public, `SignUncertainty/EntireDivFinset`) and the square-class
  membership proof of `exists_hbNodeTrial` (`at47_N_class`, `at47_div_finset`, real-axis decay). Split `G` as `f g` (`m=2d+2`,
  denominator degree minus numerator degree at least `m/2`) or `-(u-z_m) f g` (`m=2d+1`, the existing weighted degree budget).
  The WR perturbations are degree-neutral. Apply `lemma_WR` as is; export abstract recovery independently of physical sequences.
- *PM-3R (rigidity).* **Leading order done for `CommonSource`; its bounded-offset `-D_-` lower clause is `ftlfw_hb_commonSource`** (`Rigidity/HBVagueRecovery`, `HBOccupancy`; `Mixtures/SourceHB{Rigidity,Threshold,Lower}`): `abstract_recovery_of_vague`, `src_hb_vagueLimit` (full-sequence vague convergence to `hbQuadMeasure D` for crossing measures on prescribed sites with `o(c^{1/3})` offsets and the lower-gap hypothesis), `src_hb_occupancy`, `src_hb_attained` (attainment, exclusion above `B`), `src_hb_upper_threshold`, `src_hb_lower_threshold` (from `hb_blnorm_s_src_sites`), and **`src_hb_threshold`**: `B(c) = xiBar c - c_* t_m c^{1/3} + o(c^{1/3})`, unconditional. Mixtures (`Mixtures/MixtureHB{,Shift}`): `mix_hb_threshold`, `mix_hb_occupancy`, `ftlfw_hb_mixture` in the original parameter; atomic dominated sources (`Mixtures/DominatedHB`) via `CommonSource.ofCriterion`. Open: the original-chart vague limit for mixtures (via `rebase_vague_iff`), general non-atomic `lambda`, the exclusion above `A_2^*` and the vague limit of clause (4) for mixtures (the `D_2` uniformity and positive mass for `A_2 < A_2^*` are done for mixtures: `genlower_two_mixture`, `mix_two_level_positive_mass`). Plan as written: Upper threshold, vague rigidity and prescribed-site occupancy from PM-3A and `lemma_WR`; transfer to physical
  sequences with one two-zero design with detuned simple zeros `z_m < q < p < min(0, z_{m-1})`; `ds:E` for strict exclusion.
  Prove abstract recovery under the support bounds first. PM-3R-leading needs the SLK node-data bridge, `bl:norm`(a), `ds:E`/LP,
  existing two-zero transfer and source/rebase inputs; the separate bounded-offset `O(1)` lower clause needs the HB lower theorem
  and is not a parent of INT-2HB. No exact later clusters or exponential raw masses here (PA2). Do not confuse the general
  lower-side theorem with the canonical-only physical instance `fwH4bW` (`ShellHBData.airy`). No W-T2w or HB taper.
*PM-T (coverage, deferred):* `pmix:hbphase`, `pmix:hbtap` and general-`m` transfer stay independent construction results; with
W-T2w, not on a headline path. Corollary PM.11a `pmix:hbtap-wr` and `pmix:hbtap` are no longer used by any proof: since QIprojects `dace22d43` the proof of `sd:spinmoment` uses
the two-simple-zero family `F_2` at every level, including the canonical one, and recovers the measure by the
abstract positive recovery (Steps 1-4 of `pmix:rigidity`(c)), with `f = 2, r = 1, gamma = 5/2` at every spin order (`A_n ~ n^{3/2}`,
reference slit power `2f - 1/2 - r = 5/2`). Lean consequence: SD-AG needs no taper or general-`m` transfer, only `Rigidity/WRRecovery.abstract_recovery`
(and `abstract_recovery_airy`), whose hypotheses (locally finite, `nu (Ioi B) = 0`, `IdealIneq` for every admissible two-zero datum,
support in `hbSupport D`) are exactly what the proof applies to each limit `mu` and, for odd moments, to every vague limit of the positive measure `Xi_{k,n}/b` below (no crossing
structure, no signed measures). A useful new abstract statement is positive-window recovery for a sequence of measures whose physical pairing limits are
`m * int W`, `m > 0`, over the two-zero windows (avoiding the tent-bump construction that fits SPIN-M into `DesignPropertyP`). The window equality `∫W dμ = ∫W du` at every level holds because `F_2 ⊂ 𝒢_{-5/2}` (bound of `ut:G`) and Airy/HB quadrature `gt:1.0pp`(3) is valid on all of `𝒢`.

**INT-2HB** (headline 4; M). **Done for `CommonSource`, every strict HB level `m_0 >= 1` and prescribed sites** (`Integrality/HBReserve*`, `HBTerminalMass`): `int_hb_reserve_lower` (a), `int_hb_reserve_ratio`, `int_hb_reserve_R_ge`, `int_hb_reserve_measure` (b), `int_hb_reserve_weak` (c), `int_hb_reserve_sharp_R` and `int_hb_reserve_sharp_inf` (`int:hb-res-sharp`, uniform for `0 < η <= H(c)`, `H = o(c^{1/3})`); constants `hbKappa`, `hbPN` (`hbKappa_airy = kappaRes`, `hbPN_airy = 1/2`). Inputs used: PM-3R (`src_hb_vagueLimit`, `src_hb_attained`), `theorem_primal_src` (c), (d) (gives `g_*(B) = 0`; `dsl:hb-clusters` not needed), source `bl:norm`, `int_reserve_var_src`. Mixtures: `int_hb_reserve_{lower,measure,weak,sharp_inf,sharp_R,upper}_mixture` (`Integrality/HBReserveMixture`); atomic dominated sources apply verbatim with `CommonSource.ofCriterion`. Open: dominated sources with a general (non-atomic) signed measure `lambda` (needs `ShiftSource` for finite signed measures). Original plan: `int:hb-reserve` (any strict HB pair; `m_0 = 1` is `int:reserve`), a sharp law with matching
upper bounds (`int:hb-res-sharp`: normalised infimum `(kappa_N^res + o(1)) n^{-1/3} eta`, maximal reserve
`R(B_n - eta; F_n) = (kappa_N^res/p_N + o(1)) n^{-1/3} eta`, uniformly for `0 < eta <= H(n)`, fixed source and HB pair).
*Direct proof (2026-11-29; TeX rewritten to match at QIprojects `b4ea36af1`):* upper reserve by pairing the exact norm-one weak extremal
`g_*` of `ds:primal` (`g_*(B_n) = 0`, `int g_* V = 0`) against any crossing measure with ray reserve `R`, using the one-sided crossing
inequality (`pmix:crossing`(a)(1)), `bl:norm` (`C^1` local, `L^1` global) and PM-3R vague convergence (Portmanteau upper bound on the
shrinking shell `[B_n - eta, B_n)`); test side from `int:reserve-var`; lower reserve from the terminal atom (PM-3R + `ds:primal` +
`bl:norm`): a strict derivative near the simple terminal zero makes it the only zero in an isolating window, so vague convergence
and primal support give its atom weight. No repair comb, W-T2w, taper or bounded-offset refinement. `int:reserve-var` over
sources with prescribed sites is done: `int_reserve_var_src` (`Integrality/ReserveVarSource`; `FloorData.At`, compact `F` in `(0,inf)`,
crossing-measure existence a hypothesis, denominators restricted to positive as in `int_reserve_sharp`); state INT-2HB there.
The finite-mixture and dominated-source wrappers follow from the
PM-S0 constructor and `pmix:rebase`, not from PM-5 (avoids `PM-5 -> INT-2HB -> PM-5`).

**HB1** (headline 4; S-M after its inputs). **Assembled for `CommonSource` and every `FixedWeightProblem` at every strict level** (`Mixtures/{CommonSourceProblem,SourceHBLimits,HBTheorem,HBTheoremSeq}`, clause map `HB1_DESIGN.md`): `gt_hb_levels` (`HBLevelStatement`: attainment, exclusion, first support point, atomic structure, LP limit `src_hb_lp_limit`, weak infimum, ray reserve (a), (b), threshold, bounded-offset lower side `src_hb_lower_bdd`), `gt_hb_levels_fixedWeight`, `gt_hb_levels_dominated`, `gt_hb_one_src`, `gt_hb_one_vagueLimit`, `gt_hb_blnorm_src`; sequence clauses `src_hb_vagueLimit`, `src_hb_occupancy`; `wone:ftlfw` at every level with zero slack. `dsl:hb-clusters` (a), (b) (inactive sites included) and the `dsl:hb-mass` first/second-moment and off-node clauses are done for every `CommonSource` and every `FixedWeightProblem` at every strict level (proved once for sources in `Mixtures/HbSrc*`, headlines `gt_hb_{clusters,clusters_prescribed_raw,clusters_inactive,mass_first_moment,mass_second_moment,mass_off_node}_src` in `Mixtures/HBClustersSrc`; the fixed-weight `hb_clusters*`, `hb_mass_*` are their `CommonSource.ofProblem` cases; `Mixtures/HBClusters{Inputs,Vague,FW}`, `Duality/Primal/HbClusterDataShell`: `gt_hb_clusters_fixedWeight`, `gt_hb_clusters_prescribed_raw_fixedWeight`, `gt_hb_clusters_inactive_fixedWeight`, `gt_hb_mass_{first,second}_moment_fixedWeight`, `gt_hb_mass_off_node_fixedWeight`, `shellHbClusterData`, `src_hb_threshold_seq`, `hbSites_vague`). Raw masses for every `CommonSource` and (as the `ofProblem` case) every `FixedWeightProblem`, every strict level (`Mixtures/HBRawMass{Window,Tools,Shrink,Convex,NearBase,NearTerminal,Near}`, `Mixtures/SourceCardyWindow`; source headlines `gt_hb_{shrinking,near}_raw_*_src`): `dsl:hb-shrinking-raw` (`gt_hb_shrinking_raw_{terminal,double}_fixedWeight`, `gt_hb_shrinking_raw_fixedWeight_nonS`) and `dsl:hb-near-raw` (`gt_hb_near_raw_terminal_fixedWeight`, `gt_hb_near_raw_double_fixedWeight`, `_nonS`); the `exp(-gamma n^{1/3})` corollary `gt_hb_near_raw_{terminal,double}_exp_{src,fixedWeight}` (`Mixtures/HBRawMassNearExp`). **`gt:hb` (1) at every `FixedWeightProblem`: done** (`Summary/GtHbOneFixedWeight.gt_hb_1_fixedWeight`; analysis in GTHB below). Open in `gt:hb` for sources (the fixed-weight forms are complete): `rig:R` for sources (partial; in the chart variable `u = -beta s` of `bl:norm`): `att_of_upper_threshold_src` (Att from an upper threshold, Steps 0-4), `rig_R1_src` (`Mixtures/SourceRigidityAtt`), `rig_R2_src` (L^1 on the `bl:norm` window, no tail mass, `gamma -> 0`) and `rig_R3_src`, `rig_R3_src_real` (one real simple zero near `s_1`, two zeros with multiplicity near each later node, a real double zero or a conjugate pair (`rig_R3_src_later_alt`, `Mixtures/SourceRigidityLater`), none elsewhere on compacts, exact spacing limit; `Mixtures/SourceRigidityChart`). Full-line (R2) done: `rig_R2_full_src` (`Mixtures/SourceRigidityFull`, via the exact Langer identity `psiS = σ_c' · Φ_c ∘ σ_c`, `Mixtures/SourceRigidity{LangerShift,FullMeasure,FullLine}`); open only the identification with the affine `tipRescaleW`/`RigidityFamilyPackage` (needs a source Proposition T; no paper clause needs it), mixtures in the original parameter for the LP/attainment clauses, (the slack forms `C_vac >= 0` are done for `CommonSource`: `ft_commonSource_twoEdge_slack` (`wone:genlower`(1)), `genlower_two_src_slack` (`wone:genlower`(2), uniform), `ftlfw_hb_commonSource_slack` (`wone:ftlfw`, every strict level); the zero-slack forms are their `C_vac = 0` cases; the uniform zero-slack `wone:genlower`(2) for sources is done: `genlower_two_src`, `Mixtures/SourceClark{NodeSum,Nodes,Instance,Arc,Uniform}`; the fixed-weight `theorem_W1prime_two`, `theorem_W1prime_two_fixed` are its `ofProblem` cases). Possible simplification: `SourceOneLevelClusters`, `SourceNearOptMoment`, `SourceNearOptMass` are the `H = airy` cases of `hb_clusters_src`, `hb_mass_first_moment_src` and could be re-derived from them. Original plan: Final assembly only: `gt:hb` for general `(P,Q)` (the single-component case of
`pmix:rigidity` with `int:hb-reserve`, `sr:single-level`); closes `wone:ftlfw`, `wone:genlower` for all `m_0`. The node-data bridge and
the HB lower-bound construction are not in HB1 (SLK rest; PM-3R inputs). Needs PM-3R, INT-2HB, PA2, SLK,
PA1, LP1 (Paper I's M8 is done: `hbMultilevelLower_proved`, `hankelAttainment_proved`, `ChartCompactness` instances).

**GTHB** (headline 4; `gt:hb` (1), `n1:T5`, `n1:T3` at every `FixedWeightProblem`; done). Modules: `Mixtures/SigmaGapFixedWeight` (`sr_Sigma_gap_fixedWeight`, `sr_cor_gap_fixedWeight`), `Summary/GtHbOneFixedWeight` (`GtHb1`, `gt_hb_1_fixedWeight`), `Summary/N1FixedWeightSummaryFull` (`N1T5Full`, `n1_T5_full`, `n1_T3_full`).
Gap analysis of the clause "Near-optimal functionals obey `L^1` and Hurwitz rigidity (`rig:R`), near-optimal crossing measures satisfy `mu -> mu_A` (`sr:Sigma`), real optimisers have exact one-level Airy clusters with unconditional first-atom asymptotic (`sr:single-level`)":
- *`rig:R`*: the clause needs only the qualitative (R1)-(R3), that is `L^1` convergence of the profile (R2), local-uniform convergence (R1) and Hurwitz zero location (R3), under `Att` (the paper's meaning of "near-optimal"). They hold at every `FixedWeightProblem`, in the paper's affine tip variable (`FixedWeightTip.concrete_blowup_theorem_R{1,2,3}_general`, `att_of_upper_threshold_general`). The quantitative `O(E^{1/6})`, `O(E^{1/12})` rates are also done at `(H_w)` (`Rigidity/QuantRigidityRates.rig_R_rates`), for sources, dominated sources and mixtures (`rig_R_rates_{src,dominated,mixture}`), but the clause does not use them. The qualitative source (chart-variable) forms `rig_R1_src`, `rig_R2_full_src`, `rig_R3_src` are not needed for fixed weight.
- *`sr:Sigma`*: "near-optimal" is `(Gap)`. The old Lean form (`sigma_unconditional_probW`) needs `T_V <= tau_j`, hence extremal measures, because it runs through the window/design route (`sr:P`). The Hermite-Biehler route needs only `(Gap)`: `gt_hb_one_vagueLimit` for any `CommonSource` and, bridged through `SrcHBSequence` and `CommonSource.ofProblem`, `sr_Sigma_gap_fixedWeight` for any `CrossingSequence prob` with `GapCondition` (vague limit, local boundedness), whence `sr_cor_gap_fixedWeight` (`srCor_of_vague`). Still extremal-only: the design-escape clause of `sr:Sigma` (3) and the ultrafilter components of `SigmaConclusion`, neither used by `gt:hb`.
- *`sr:single-level`*: `one_level_clusters` (`Tendsto` form of the cluster positions), `one_level_d1_asym_c0` and `one_level_near_opt_mass_c0` give (a) and (b) with `b = c_0^*(w,Q)`; the exact first atom was already closed by `FiveTerm/SingleLevelC0Star`. The position rate `u(t_k^*) = a_k + O(c^{-1/18} (log c)^{1/6})` of (a) is `Rigidity/QuantRigidityRates.sr_single_level_position_rate` at `(H_w)` (`k = 1`: `O(c^{-1/3})`), with `_src`, `_dominated` and `_mixture` forms; `gt:hb` does not state it.
- *`n1:T5`*: item (1) cites `int:obstr` for attainment in `(H_w)`, which is `int:obstr` (a) (done); (b) is about spin cones. Item (2) cites `gt:hb` at `(H_w)`: (2) was in `N1T5`, (1) is `GtHb1`.

**PM-S0** (headline 4; S; independent). **Done** at general finite signed Borel `lambda` on `[0, S]` (`Mixtures/DominatedFloor{Series,Small,Large,Sufficiency}`: `pmix_floor_equiv_dom`, `pmix_floor_two_sided_dom`, `pmix_floor_fixed_charge_iff_dom`, `exists_dominatedSource_family_of_criterion`) and for a `ShiftSource` (`Mixtures/Floor*`): necessity `FloorData.At.criterion` (from one charge), sufficiency and constructor `floor_criterion`, `CommonSource.ofCriterion` (derived from `pmix_floor_two_sided_dom` in `Mixtures/FloorSufficiency`; the two-sided coefficientwise and pointwise comparison for any `h > 0` is `pmix_floor_two_sided_dom`). The atomic coefficient analysis (`FloorSmall`, `FloorLarge`, `FloorMoment`, `FloorCompare`, `FloorQ0`) remains the input for the comparison product `Q_0`. Paper statement: `pmix:floor-criterion` (uniform Cardy floor iff
`lambda({0}) > 0` and `A(x) > 0`). Necessity: `cardyV_laplace` at `beta = 1/(2x)` gives `A(x) >= d Q_0(e^{-4 pi x}) > 0`, and
`x -> inf` gives `lambda({0}) >= d` (TeX rewritten to this Laplace argument). Sufficiency: first nonzero
moment `M_m`, binomial bound `|U_{a,k}/(binom(k,m) a^{-m}) - b_m| <= TV R^m (e^{kR/a} - 1)` (small `k/a`), `|x^k - y^k| <= k|x - y|`
(middle range), zero-shift domination (large range). Export a `CommonSource` constructor with existential comparison data (`h = 1`,
`FloorData.m := m`, `FloorData.mu := 1`, `a_0 > max(S_lambda, m)`; `FloorData.At` needs only the lower comparison). The two-sided
coefficientwise comparison is part of the label: prove it before marking the label done. 
**Non-atomic `lambda`: the route taken (agy `lambda1`, steps 1-5 done).** `ShiftSource` is measure-backed: weight `w`, a bound `S`, and the Jordan pair `(mu_p, mu_n)` of finite Borel measures carried by `[0, S]` (the form of `FiveTerm/CtuWeightMeasure`); `cardyV`, `ampl`, `amplC`, `srcFun`, `zeroMass` are integrals, and `ShiftSource.ofAtoms`, `ofProblem`, `MixtureData.toSource` are the atomic constructors with bridge lemmas (`ofAtoms_cardyV`, `ofAtoms_ampl`, ...) to the finite sums. The Cardy asymptotes `real_asymp`, `complex_asymp` come from `ctu_weight_signed` with a uniform bound on `ctuBS`, so their charge threshold is an existential `c_1 >= max 1 (24 S)` (consumers that fixed it, e.g. `exists_smoothWeight`, `cmp_window`, `src_cardyV_mul_jAiry_window_ratio`, take the maximum with it). The Laplace identity, the kernel Fubini swap, `pmix_crossing_b_meas` with `comb_term_le` (`Mixtures/CrossingB`) and PM-S0 sufficiency (`CommonSource.ofCriterion`, from `pmix_floor_two_sided_dom`) are proved once, at measure level; the `Dominated*` statements for the amplitude, the Laplace identity, continuity and crossing (b) are corollaries through `DominatedSource.toShiftSource`. Hence every `CommonSource` theorem in `Mixtures/*`, `Integrality/*`, `Duality/*` (about 110 files) holds for a compactly supported signed Borel `lambda`, atomic scopes being instances; the import cycle was broken by `Mixtures/NullAmp`, `PmixJetsAmp`, `KernelProd`. Step 4 earlier made `Mixtures/JetsBase` source free (`JetAmplitude`, `qChart`, `xChart`, `shift_integral`), so `FiveTerm/UpperDatum` reaches `Jets` and `WeightAxioms` no more; `Mixtures.Source` itself is reached by 770 `Upper*` files. Not done at general `lambda`: the discrete `AdmissibleSpectrum` wrapper of `pmix:crossing`, `int:obstr`(b), the test-class identity of `pmix:dominated`; `int:main` (gap, rigidity and cluster clauses) is done for every `CommonSource` and dominated source (`IntMainSrc`, `IntMainClusters`), its five-term corollary is at `(H_w)`. Cleanup: the rest of the parallel `DominatedSource` API (`TestClass`, `gVac`, thresholds, `DominatedWeight`, `DominatedJets`, `DominatedFloorSeries`) can be derived through `toShiftSource` in the same way.
*Design of the compact signed source (review 2026-12-05, external; checked against `positive_mixtures.tex`; implemented in step 5):* the source is a pair of finite positive measures `lambda^+, lambda^-` on `[0,S]` with `I(f) = int f dlambda^+ - int f dlambda^-` (`sInt`); Cardy weights, reduced weights, amplitudes and the vacuum pairing are defined through `I`. For the floor use the three regimes of the TeX proof with `U_{a,k} = I((1-r/a)^k)`, `a >= S`: small `k/a` (first nonzero signed moment `b_m > 0`, finite Taylor remainder against `lambda^+ + lambda^-`); intermediate `delta <= k/a <= R` (uniform exponential approximation on the compact support and the positive minimum of `A`); large `k/a`: with `m_0 = lambda({0}) > 0` choose `eta > 0` with `(lambda^+ + lambda^-)((0,eta]) < m_0/4` (continuity from above of a finite measure), then `R` with `M exp(-R eta) < m_0/4`; for `k/a >= R`, `0 <= (1 - r/a)^k <= exp(-k r/a)` gives `U_{a,k} >= m_0/2`. This replaces `FloorLarge.exists_rho` (a smallest positive shift, available only for finitely many atoms; it is false for general compact measures accumulating at 0, so do not port it) and removes the minimum-gap requirement. The Laplace identity is derived by positive-kernel domination before passing to differences. `ShiftSource.tv = mu_p(R) + mu_n(R)` is an upper bound for the total variation of `lambda` when `mu_p`, `mu_n` overlap (equality for the Jordan pair). Keep the fixed-charge floor distinct from the eventual common-source theorem; PM-S0 gives no five-term expansion for signed mixtures.

**PM-5** (headline 4; S for the clauses already in Lean). `pmix:main` (assembly), `pmix:dominated` (Corollary PM-S, Laplace-positive signed Borel `lambda` through `CommonSource.ofCriterion`). `Mixtures/PmixMain` packages the proved clauses (`pmix_main_*`, `pmix_dominated_*`); what remains is listed in Best next steps item 2. All inputs are in Lean: PM-0 to PM-4, PM-S0, PA2 HB forms, INT-2HB,
INT-3 (`int:hb-integer`), INT-4, PM-0b, and the `pmix:liminf` clause of (1) (`pmix_main_1_liminf`, unconditional); (4) and the offset and `pmix:D1` parts of (3) also contain the mixture forms of the `D_2` and positive-mass clauses of `pmix:rigidity`.

**SPIN-Z** (headline 1; done modulo the two certificate hypotheses, which the counting rule under `sr:cor` accepts). `isl:main`, `isl:finite`, `spinnotes:K1`, `K2`, `K4`, `K4a`,
`L0a`-`L9`, `L3a`, `L8a` (`spinnotes:K3` left the paper at PR 311; it and the explicit real-collar bounds are in the note
`notes/tex/spinning_integer_alternative_proofs.tex`). Computer-assisted in the paper: exact-rational whole-slit bounds and the first
intermediate-spin regime (K.4(2)); Arb enclosures for the small-spin edge excess (K.4(1)) and the remaining intermediate boxes
(K.4(3)); exact-rational plain bounds (K.4a). `spinnotes:L8a` (sharp-cutoff rigidity: the tapered sum tends to the normalised Airy
profile `G_Ai/(2 A_*)`, `G_Ai = -Ai^2/(u - a_1)`, with total-variation limits of the signed and absolute energy measures) and
`spinnotes:L3a` (variable-radius unslit tip averaging, the scaled tip bound `C a^P d^{-P} e^{-c a d^{3/2}}`) are proved here; L.8a
rests on L.5-L.7, `ap:lemHp`, `ap:thmQ`(4), `lam:thmB` (equality case, `airy_sign_equality_iff`).
- *Decision:* in Lean the enclosures are one named hypothesis structure `SpinZEnclosures`, one field per item, each stated
  exactly as the paper's check asserts it, with its box; SPIN-Z proves `isl:main`, `isl:finite` (and L.8a) from it. Kernel-checked
  certificates wait until the other headline work is done (`decide +kernel` on exact rationals, or Mathlib's `dyadic_interval`;
  the `QVCheck` `native_decide` chain is not an acceptable precedent).
- *Fields (paper at `80acaed64`):* (1) the small-`Delta` compact symbol `P_4` on `0 <= Delta <= 5e-5`: the edge saddle excess, a
  bound on the nonnegative clamped excess `(E_eff - Delta Re h_4 + Delta r_*)_+` with `D_e < 3.73` (Arb), and the whole-slit
  trial-radius envelope `T_{A,Delta}` with `D_s < 10.94` (exact rational), so `D_tot < 14.67` (the statement also allows
  `<= 16.46 < 20`) and `12 C_1^new <= -c_{1,P_4} Delta^2`, `c_{1,P_4} > 40`; the positivity `Re e_a > 0` on slit and edge
  (`c_e/x_0^2`, `c_e'/u_0^2`); (2) K.4(2), `5e-5 <= Delta <= 0.0038`: one unregularised symbol `P_{4,0}` (explicit coefficient
  matrix of `p_2, p_3, p_4`) with the exact-rational bounds `(2/pi) int S/v^2 < 13.2 Delta^2`, `(2/pi) int (E + Delta r_*) < 8.4
  Delta^2 + 0.00165 Delta`, weighted Wiener integral `< 70`, giving `12 C_1^eff <= -4.2 Delta^2 <= -1.05e-8`
  (`verify_spinning_integer_pf_unregularized.py`, now the only K.4(2) route); (3) K.4(3), `0.0038 <= Delta <= 0.072`: a finite
  contiguous box cover (twenty boxes in the Arb log, seven in the reduced-envelope route) with the stated `W_abs` bounds; (4) K.4a:
  `f'' < -117.6` on `[0, 0.004]` (so `c_quad = 58.8`) and `12 C_1^orig < 0` for `Delta in [0.072, kappa/2)`. The former real-collar
  item (`W = 0.037`, the `e_a` step, `h_4/xi^2 < -0.55`, `M_15`, `M_{e^{0.5}}`) is no longer a paper input: K.1 now holds for every
  `b_t > 0`, a collar existing by continuity at the tip and `|w(0)| < 1`. K.2 covers only the unregularised multiplier
  `M_{K,0} = exp(a Delta P_{K,0})`, tip vanishing of order 2, inversion at `|q| = 3/2` costing `O(Delta |zeta|^2)`; L.3a and L.4(b)
  use `M = exp(a Q)` and `h = P_{4,0}(q_*)`; L.2(2)'s spin-zero floor is `rho_B(2s,0) * 2s >= (c_2/4) s e^{2 gamma a}`; the H.1
  folded slit density is at most `2 v'(x)/(pi X)`; L.5 is stated for a bounded range of cutoffs `u_{1,n}` (`T_n = kappa_* a - s_a
  u_{1,n}`), as L.8a needs. Fields (1) (slit part) and (4) need only exact-rational or elementary-function bounds; the edge
  enclosures need a Ball layer (Mathlib has none: reuse `ThirdParty/interval`). A smaller `c_quad` may be possible (unverified,
  `R557`).
- *Lean-friendly discharge routes* (`notes/K4_LEAN_PATH.md`, exact-rational or interval certificates plus an analytic transfer
  proved there; `python-flint` not needed): an exact-rational `P_4` edge (`verify_spinning_integer_p4_edge_{outer,tail,full}.py`;
  `D_e < 4.759`, `D_tot < 15.70`, `c1_{P4} > 43.10`; the weaker constants still close Part L); a seven-box cover for (3)
  (`CERT_POLY_LEGACY=0`, worst margin `-1.776e-4`), built on the global plain tip bound `f'' < -111` on `[0, 0.072]`
  (`verify_spinning_integer_plain_global.py`); the explicit real collar of the alternative-proofs note is a further, now optional,
  route. The single-anchor homotopies are notes-level, not consumed by Part L. A field discharged by one of these routes is stated
  with that route's constants and says so; the paper's form stays the default.
- *Run 1 (done):* route outline `Spin/SPINZ_ROUTE.md`; `Spin/SpinZEnclosures.lean` (`SpinZEnclosures`, `SpinZAuxEnclosure`, with the explicit
  closed-form definitions they use; fields not discharged); `Spin/SpinZAssembly.lean` (`isl_main_of_lower`: the sandwich for the certified class
  `B`, every `eta >= 0`, with attainment, from the named input `SpinZLowerBound`). Finding: `eq:K-aux3` (16 endpoint checks of the auxiliary
  measure, section K) is a computer-assisted check not in the field list above; it is `SpinZAuxEnclosure`, a second hypothesis structure.
  `int_cont_spin` is for integer multiplicities and does not give the integer-spin lower bound; no Lean exists for the Poincare/Kloosterman
  layer.
- *Run 2 (done):* `Spin/SpinZWider.lean` (`spinWiderIntThr`, `spinWiderIntThr_sandwich`, `isl_main_Abar_of_lower`: the `C = Abar`,
  `0 <= eta < 1/2` middle term of `isl:main`, from `SpinZLowerBound`), with `SpinZWiderEval` (`spinEvalWider_lift_certified`: the bistrip
  continuation of every certified test, odd Laguerre and radial `hMaj` generators), `SpinZHMajHolo` (`hMaj_exists_holo`: `hMaj` extends
  holomorphically to `Re z > -2a`), `SpinWiderHelpers` (leaf module, the formerly private `SpinS4Assembly` helpers made public; run 3 removed the run-2 copies); `Spin/SpinZFinite.lean`
  (`isl_finite_a_of_lower`, `isl:finite`(a)); `Spin/SpinZP4Identities.lean` (`eq:K16`, `eq:K17`, the `q = q_* U` identity, `P_4'(q_*) = g_1`);
  `Spin/SpinZTipZero.lean` (`szF12 kappaStar 0 = 0`). The `d_0` identity `szD0 = d/dDelta szF12` at `0+` (route 2.3f, through the
  Poisson formula `eq:H2` for `F_*`) is done: `Spin/SpinZD0Identity.lean` (`hasDerivWithinAt_szF12_kappaStar_zero_szD0`).
- *Run 3 (done):* dedup (`SpinWiderHelpers` leaf, `SpinZWiderHelpers` deleted); analytic part of K-aux (`SpinZAuxTangent`, `SpinZAuxPoisson`,
  `SpinZAuxIntegrable`, `SpinZAuxMargin`: `x(v) - b >= v^2/(2 pi)`, `eq:K-aux1`, `eq:K-aux2`, endpoint-minimum principle, `aux_margin_plus/minus`);
  tip coefficient (`SpinZSzC1Integrable`, `SpinZSzC1Mono`, `SpinZSzC1Tip`: `szC1` integrand integrable, `eq:F22`, `eq:F23`).
- *Run 4 (done):* Poisson layer of `isl:H0`: `PoissonJensen/HalfPlanePoisson` (`halfPlane_poisson_repr`, generic bounded holomorphic Poisson formula),
  `SpinZRhpPoisson` (`rhp_poisson_folded`), `SpinZSlitChart` (`zetaB`, `zetaB_real`, `zetaB_edge`, `zetaB_slit_tendsto`), `SpinZEqH2` (`eq_H2` for pull-backs
  `Re(Ghat o zeta_{b_t})`), `SpinZMultiplierCauchy` (`eq:H4`).
- *Run 5 (done):* `eq:H2` for every bounded even real-symmetric holomorphic `G` on the slit strip: `SpinZCsqrt`, `SpinZChartBij` (`zetaB_bijOn`, `psiB`),
  `SpinZChartSlit`, `SpinZChartCover` (`zetaB_surj`, `zetaB_fiber`), `SpinZChartDescent` (`exists_descent`), `SpinZEqH2Slit` (`eq_H2_slit` with `h_slit`, `h_edge`
  as boundary limits); `SpinZSeriesInversion`, `SpinZMultiplierInverse` (`M^{-1} M = 1`, `multiplier_inversion_exp`, the Fubini step of `eq:H28`),
  `SpinZMultiplierFamily` (`isl:eq-H3` bounds/holomorphy, `eq:H4` for the family).
- *Run 6 (done):* `SpinZMultiplierSummable` (uniform `l^1` bounds `|m_n|, |m_n^{-1}| <= C 2^{-n}` on `Re zeta >= 0` from `eq:H4` at `rho = 2`; `multSymbol_inversion`: `eq:H28` for the family and every bounded
  `H`); `SpinZChiralKernel` (`chiC`, `eq:F9` `norm_chiC_sub_le`); `SpinZChiralLaplace` (`integral_chiC_sq_gaussian`); `SpinZBromwichChiral` (`integral_Ioi_chiC_laplace`, `fourier_bromwichF`, **`bromwich_chiral`** =
  `eq:H20`, by Fourier inversion); `SpinZBromwichSeries` (**`bromwich_series`** = `eq:H8` for summable `m`); design note `Spin/SPINZ_POINCARE_DESIGN.md` (route 2.2 split into Part A explicit
  densities/estimates and Part B identification; 2.1b, 2.1d independent of 2.2).
- *Run 7 (Part A):* `NumberTheory/Kloosterman` (`kloo`, `|S| <= c`, periodicity), `SpinZDensity` (`rhoC` = `eq:L4`, `eq:F-common`), `SpinZDensityFactor` (`eq:L5`), `SpinZDensityL6` (`eq:L6`, `eq:F10`),
  `SpinZDensityF11` (`eq:F11`, summability), `SpinZDensityL7` (`eq:L7`, `C_0 = 3200 pi^2/3`), `SpinZVirasoroD` (`D_a` bounds, `rho_V > 0`, `rho_V >= D_a D_a/sqrt`), `SpinZNarainIntervals` (disjoint intervals of `eq:L8`).
- *Run 7 (partial):* `eq:H9` (`SpinZBromwichSubtract`) and `eq:H10` (`SpinZBromwichAlgebra`) proved; route 2.1d (`SpinZH8Kernel`, `SpinZH8Holo`, `spinZ_H8_strip`) proved.
- *Run 8 (Haiku):* `eq:H11` (`SpinZBromwichH11.eqH11`) proved; 2.1d completed with closed-strip continuity and real symmetry (`h8F_continuousOn_strip`, `h8F_conj`).
- *Run 8 (Sonnet, Part A):* `eq:F20` and the `c >= 2` sigma density bound (`SpinZDensitySigma`, constant as in the paper); Narain weights and fibre floors `eq:L14`, `eq:L15`, (1,0) fibre (`SpinZNarainWeights`, `SpinZNarainFibre`); `eq:L12` and the `c >= 2` line of `eq:L11` on `{Y <= gamma a}` with explicit constants under the named Narain floor `NarainDominates` (`SpinZDominanceLow`).
- *Run 9 (Sonnet, Part A, done):* `eq:L11` complete for `a >= 100` (`SpinZDominanceC1`, `SpinZDominanceSing`, `SpinZDominanceHigh`, `SpinZDominance`: `c = 1` all `E`, `c >= 2` high `Y`, combined with `eq:L12`); the Narain measure `B` (`SpinZNarainTheta` `Theta_R(i) <= 14(R + 1/R)`, `SpinZNarainNorm` `int g = 1`, `SpinZNarainCSing` `C_sing < infinity`, `SpinZNarainMeasure` `B`, `B_eff >= B/2`, thermal bound) and the identification of its energy density with the fibre densities, discharging `NarainDominates` (`SpinZNarainDensity`, `SpinZDominanceNarain`).
- *Run 10 (Sonnet, Part A):* `eq:H13` (cases A and B; `SpinZH13Integrals` power-law integral, `SpinZH13Core` real cores `coreA`/`coreB`, `SpinZH13Setup` `eRaw`/`K1M`/`bL_bounds`/Taylor identity, `SpinZH13Line` pointwise Bromwich bounds and the `E_raw` matching via `eqH11`, `SpinZEqH13` `eqH13`, `eqH13_family`).
- *Paper-form headlines (`Spin/SpinZPaper`):* `isl_main_paper` (`isl:main`: both clauses, the constants uniform in `eta`, with the `B`-chain, greatest-element and swap-invariant-measure clauses and the `Abar` chain on `0 <= eta < 1/2`), `spinZ_L4_paper` (L.4 with the wider-cone and `Abar^J` clauses and the nonemptiness the junk `sInf` needs), `spinZ_K4a_paper` (K.4a(2) at every `kappa`, from the structure `SpinZK4aPoint`, the point bound `f_kappa < -0.005` of the script's Check 6a, which the field `k4a_far` does not carry), `isl_finite_paper`. The certificate scripts are named in the module docstring. `spinZ_K1_paper` (`Spin/SpinZK1Paper`, `spinnotes:K1` under `K1PosHyp`: K.1(1) with `eq:K11` at both corners and the cap equivalence `L ~ R` (`cap_L_asymp`), (2) `eq:K12`-`eq:K14`, (3) `eq:K15` with the paper's `S*_slit` as the infimum over all admissible radii and supremum over all `u >= 0` (`Spin/SpinZK1Literal`: `p4PsiStar`, `p4SlitSstar`, `p4SlitSstar_le_of_cauchyWitness`, `measurable_p4SlitSstar`, `spinZ_eqK15_literal_a3`), (4) `eq:K16`, `eq:K17`, the inversion; the real-collar clause of (4) is not restated). `isl:finite` in the paper's derivative-functional form: `Spin/{SpinDerivCayley,SpinDerivSpan,SpinDerivVac,SpinZDerivFinite}.lean` (`isl_finite_derivative`: triangular Cayley chain rule, span identity with the odd Laguerre products, vacuum values of derivative functionals, `spinDerivThr_eq_spinLagThrN`).
- *Part L (done):* `eq:H15`, `eq:H18`, `L.0b`, `L.3`, `L.3a`-`L.8`, `L.8a`, `isl:finite`(b)-(c) and the downstream integrality results are proved from `SpinZAuxEnclosure` and `SpinZEnclosures`; the module map is `Spin/SPINZ_PARTL_PLAN.md`.
- Needs SPIN-S4 (done), SPIN-D (done).

**INT-T, rest** (headline 1; L, about 5.1k done). `int:cheb` is **done** at the paper's floor `640 N^2` (`cheb_filtered`, `corr_filtered`, `Integrality/{FejerKernel,FilteredKernel,CorrFiltered,ChebFiltered}`), so `int:main`'s polynomial prefactor can use the quadratic floor. Remaining: `int:sonine` and `int:repair` for real `w >= 1` (Lean has
integer `w` only, `Integrality/{WeberLaplace,HankelSonine,RepairHankel}`, with `max 4 (2048 pi^2 B^2 e^{16 pi B})` for the
`int:sonine` bound in place of the paper's constants; the real-weight route compresses the Hankel operator at real `w >= 1/2`,
since PRs 299/301). INT-R uses the abstract projection repair (real `w >= 1`); INT-R0
needs pointwise crossing identities on the band.

**INT-2** (headlines 1, 4; M-L). **Done at `(H_w)`, `m_0 = 1`**: `int:reserve` (normalised slope `(kappa_res + o(1)) c^{-1/3} eta`,
maximal reserve `(2 kappa_res + o(1)) c^{-1/3} eta`, `kappa_res = 1/(2 ell_V L_*)`; lower half uniform in `0 < eta <= H c`, `H = o(c^{1/3})`, no lower
restriction on `eta`, by the terminal-atom argument), `int:res-bound`, `int:res-meas`, `int:reserve-var` (`Integrality/Reserve*`). Partial:
`int:hb-reserve` ((a)-(c) at every strict level for `CommonSource`, signed Borel `lambda`, and finite mixtures by INT-2HB), `int:strict-weak` (`int_strict_weak` at `(H_w)`, `src_T_weak_eq_T_V` for `CommonSource`, `mixture_T_weak_eq_T_V`). Remaining: none (PM-5).

**INT-3** (headline 1; M). `int:hb-integer` **gap done for every `CommonSource` and every strict HB level** (`Integrality/HBInteger*`, `HBRound*`, `HBSite*`, `ChebUKernel`: `int_hb_integer_gap` `0 <= B_n - B_n^Z <= exp(-L(xi_*) n + C n^{2/3})`, `IsGreatest` so `B_n^Z` is attained and not junk; `int_hb_integer_gap_fixedWeight`; `int_hb_integer_optimiser` attainment via `int_obstr_a_src` and mass `>= 1` at every prescribed site). Route differs from the paper: sites are rounded down on the real side, the fractional defect is absorbed by a U-kernel density reproducing point evaluations (`ChebUKernel`) and Hankel repair (`site_defect_repair`, `hb_round_measure`), and the ray is integerised by `int_atom_lam` (the exact-target `int:atom` with an arbitrary starting measure; `int_atom_common` re-derived from it); no integer Chebyshev/Fejer grid at the sites. Cluster-mass equivalents and exponential concentration at the terminal and subsequent nodes, sequence form (`Integrality/HBIntegerClusters`: `int_hb_integer_clusters_src`, `_fixedWeight`; windows of radius `e^{-alpha n}`, `alpha < L` terminal, `alpha < L/2` later; satisfiable by `int_hb_integer_spectra_exist`). Positive finite mixtures in the original parameter (`Integrality/HBIntegerMixture`, `HBIntegerClustersMixture`: `int_hb_integer_gap_mixture`, `int_hb_integer_optimiser_mixture`, `int_hb_integer_clusters_mixture`; the paper states INT-3HB in the rebased parameter, so this makes its rebasing remark explicit). `int:main` (Theorem INT-3, the canonical Airy case `m_0 = 1`): the sharp gap at every scope (`Integrality/IntMainSrc`: `int_main_gap_src`, `_dominated`, `_mixture`) and the corollary clauses of the integer optimisers (`Integrality/IntMainClusters`, `IntMainClustersMixture`): the cluster positions of the real optimum are exposed (`gt_hb_clusters_src`, `gt_hb_clusters_mixture`) so that the integer window mass is compared with the real atom (`int_main_clusters_{src,mixture}`, `int_main_cluster_mass_equiv_{src,mixture}`), and Airy rigidity is the near-optimal source/mixture package of `Mixtures/SourceD1`, `MixtureOneLevelComplete` applied with `tau = T_Z` (`int_main_rigidity_{src,mixture}`). Original plan: `int:main` and `int:hb-integer` (the HB-site version, with the same cluster-mass and concentration
clauses at every fixed terminal or later HB node). Split by true dependency: the gap bound needs INT-1, INT-2, INT-T, W-P6 (and the
actual repair prerequisites, e.g. `int:shell-inv`); `int:hb-integer`'s gap adds INT-2HB and only a polynomial floor (staging in
section 1.1); the cluster clauses need PA2 (`dsl:one-level-clusters`, `dsl:hb-mass`, `dsl:near-opt-mass`); the five-term corollary is
done at `(H_w)` (`FiveTerm/IntMainFiveTerm`).

**INT-4** (headline 1; M). `int:obstr`(a): **done at `(H_w)`** (`Integrality/IntegerObstruction.lean`: `int_obstr_a`, `int_obstr_a_primal`), **and for sources and mixtures** (`Integrality/IntegerObstructionSrc.lean`: `int_obstr_a_floor`, `int_obstr_a_src`, `int_obstr_a_mixture` and their `_primal` forms; `FloorData`/`CommonSource` at `12 a_0 <= c~`, mixtures at the rebased charge; general non-atomic `lambda`: `int_obstr_a_dom`, `int_obstr_a_primal_dom` in `Mixtures/DominatedObstruction` for every `DominatedSource` and compact `F`; supremal integer gap attained, `Delta^Z = Delta^R` iff some attaining real measure is integer-weighted, and at every fixed charge `12 S <= c~` strictness iff every attaining real measure has a non-integer atom); The label `int:obstr` stays partial because (b), swap-invariant spin cones, is partial in INT-S (`int_obstr_b`, `int_obstr_b_sym`).

**INT-S** (headline 1; L). **Done:** `int:axis-trace` (`spin_axis_trace`, slightly stronger than the paper), `int:cheb2d-explicit` (`cheb2d_explicit`).
**Partial:** `int:cos2d-repair` (`cos2d_repair`: existence of a crossing-exact continuous exterior density with the `(int:r2d-bound)` estimate, using
`sigma(R^2) + mu(R^2)` for `||eta||_TV`; the operator form `D^{2D}[eta]` is not stated; `cos2DOp_inv` is `(int:AR2d-inv)`); `int:obstr`(b) (`int_obstr_b`,
`int_obstr_b_sym`: `Delta_best^R` taken as `a + T^B`, a certified threshold; the identification with the real optimum via `spinDSD` is not part of the theorem).
**Not formalised:** `int:cheb2d` (filtered floor `C_2D N^4 log^4(2N)`). `int:cont-spin` is formalised (INT-7, Best next steps item 3); its reserve is the Virasoro product source of `dsl:reserve` with weights `(1/2,1/2)`, the Lean `dslReserve`.
Needs SPIN-S4 (done), SPIN-D (done), DU-G (done), INT-1 (done), INT-4, INT-T, FIVE-U (done: `five_term_upper_vir_uncond`).

### 2.2 Done packages (one line each; declarations in `THEOREM_MAP.md`)

- **FIVE-0** (Virasoro data): constants, Langer, phase locking, half-disc geometry, outer function `Gout` with `gout_outerDatum`,
  chain to `cts:main`, jets `g1Out_eq_g1Vir`, `g3Out_eq_g3Vir`, `gamma0_eq_gamma0Of_out`, `comb_minimum_virasoro_c0Star`
  (`FiveTerm/`, about 16.7k). The general amplitude is PM-0b (below).
- **PM-0b** (`ctu:jets` (b), (c), `ctu:common-functional` defect/minimum/equality, `pmix:jets`, `pmix:jensen` at general `(w,A)`): `Mixtures/{JetsAmp,JetsOuter,JetsAmpIntegrals,JetsG1,JetsG3,PmixJets}.lean` (`JetAmplitude`, `g1OutWA_eq`, `g3OutWA_eq`, `I1Amp_mul`, `I3Amp_mul`, `goutWA_factor`, `c0Star_WA_succ`, `goutWA_sigma_formula`, `comb_*_WA`, `pmix_jets_common`, `pmix_jensen_full`; scopes in 7.6, 7.7).
- **FT-H4b** (`ft:H4b`, `ft:WP`, `ft:WR` at the HB levels, `ft:C5c` at every HB level): `FoldTip/{Hypotheses,WindowPairing,DualMeasures,FixedWeightSetting,FixedWeightCrossing,ProfWinLimit,FixedWeightDualDesigns}.lean` (`FTH4b`, `lemma_WP`, `lemma_WR`, `ft_WR_hb`, `ft_C5c`, `fwH4bW`, `ft_C5c_fixedWeight`).
- **FT-3..6** (Paper I's `ft:FT` at its abstract hypotheses, with the lemmas it uses; `FoldTip/{SlitAveraging,ChartCalculus,TailsAndSlope,BlowupCompactness,QualitativeRigidity,HBQuadratureLinear,FiniteDiscBound,ZeroRigidity,WeightRecoveryGeneral,QuantitativeC5d,TheoremFT}.lean`, about 10.3k lines, with edits to `Hypotheses`, `Instances`, `DualMeasures`): `ft_L1` (`ft:L1`), `ft_L2` (`ft:L2`), `ft_riesz` (`ft:riesz`), `ft_WR_general` (`ft:WR` for any real entire `N`), `ft_C1`, `ft_C2_sharp`, `ft_C4_C5a`, `ft_C5d_qual`, `ft_C5b`, `ft_C5d_zeros`, `ft_C5d_remainder`, `ft_C5d_log`, `ft_C3_param`, `ft_C3_log`, and the headline **`ft_FT_paper`** (conclusions (C1)-(C5d) under `FoldTipMeasurable`, `FTH1`, `FTH2`, with `c̃ = c`; (C5c) under `FTH4bPaper`). `ft_twoEdge_lower_paper`, `ft_twoEdge_lower_hb_paper`, `ft_sub_paper` take the chart `ch` and the paper's violator hypotheses only (`fto1:thm` lower bound, `fto1:sub`); the two-sided expansion `ft_twoEdge_expansion` has no `ch`-only wrapper. Axioms `[propext, Classical.choice, Quot.sound]`.
- **FIVE-S** (Virasoro outer function): `outerS1`-`outerS4` (`FiveTerm/Outer*`, `Complex/StripBdryFunctional`; about 12k).
- **FIVE-L** (lower half of `thm:spinless-expansion` at Virasoro; `FiveTerm/Lower*`, about 47k lines beyond the earlier lower files; design
  `FiveTerm/FIVEL_DESIGN.md`): **`spinless_lower_of_inputs`** (`LowerMainVirasoro`), unconditional:
  `exists Cm c1, forall c >= c1, c/lambdaV + Aopt c^{1/3} + c0Star + c1Langer c^{-1/3} + d2Star c^{-2/3} - Cm c^{-1} <= virasoroProblem.Delta_best c`
  (the first display of `cts:lower-main`, Theorem C9; Lean's `c` is the paper's `c' = c-1`, and `FixedWeightProblem.Delta_best c~ = c~/12 + T_V c~`
  is the paper's `Delta_best(c~+1)`). `lowerPhase_virasoro` (concluding `LowerPhaseStatementSharp`, converted by `spinless_lower_of_phase_sharp`) feeds `lowerPhase_of_inputs` proved theorems only: `lowerPrelim_virasoro` (`rem:corL`(b),
  `corL_virasoro`, `c0Star_neg`); `virasoro_combined` (`cts:rosc-uncond` (4), vacuum term normalised `gVac/(2 pi cardyNorm)`, consistent with the
  paper's `M[g] = 1`; adds the band hypothesis `T <= Delta(-A_thr)`, the out-of-band thresholds are handled in `lowerPhase_of_inputs`) with
  `virasoro_cardyNorm_nonneg`; `lowerPass2_of_chart` (`ctl:pass2`); `virasoroChart_holds` (`cts:cauchy-dual` (1), `cts:phic-exp`, through
  `fj_inverse_chart`, the inverse-chart half of FJ `fj:lemma`); `virasoroBoas_holds` (`cts:boas`, `ctl:freeze`: `boas_freezing_estimate`,
  `boasH_growth`, `virasoro_lowerBand_lower_bound`). Supporting: `virasoro_dual_pairing_bound` (`|2Y| <= C c^{-4/3}`), `virasoro_kedge_signed`
  (`cts:Kedge-signed`), `virasoro_kedge_outer_of_delta` (`cts:Kedge-outer`), `virasoro_dual_id` (`cts:dual-id`), `virasoro_D_orth`, `virasoro_rosc`,
  `virasoro_rosc_mass_expansion`, `edge_hankel_one_virasoro`, `edge_hankel_two_virasoro`, `besselV_three_term`, `besselI0C_two_term_sharp`
  (`cts:edge-hankel`; `G` is the defined Hankel integral, Hankel inversion is not formalised), `dimension_ge_of_phase_ge_sharp`, `lowerPhase_of_inputs`.
  Not formalised: `cts:cauchy-dual` (2), the fold reduction FJ (1), the multiscale
  `ctl:dyadic` bootstrap (off the headline path), `teb:quant_c1_near` (needed only at general weight when `c0* >= 0`), `rem:thmOloc` (not needed).
  The shared fine-order lemmas FS.1 (`SignUncertainty/FineOrderSigned*`) and FS.2 are used phase-free.
- **FIVE-U** (upper half of `thm:spinless-expansion` at Virasoro; `FiveTerm/Upper*`, 870 files, 173.6k lines; design `FiveTerm/FIVEU_DESIGN.md`, notes `FiveTerm/notes/`): **`five_term_upper_vir_uncond`** and
  **`spinless_expansion`** (`UpperFiveTermVir`), unconditional. Route: U-Ai (`exists_airySiteCurve`) and U-S (`UpperDesign`, `UpperEstimates`: the concrete comb `h0Vir = EeExt delta · BD`, statements `E0`-`E9`, the amendment
  `UpperEstimatesA5`), reviewed against the TeX; the estimate contracts `E0` (`e0`, `e0ii'`), `E1` (`e1`), `E2` (`e2`), `E3` (`e3_final`), `E4` (`e4_final`), `E4b`, `E4c` (`UpperE4cAll.e4cAll`), `E5` (`e5_of_e6 e1 e2 e6`), `E6` (`UpperE6.e6`),
  `E7` (`UpperE7Complete.e7 := e7_of_virasoro (e7Of virasoroUpperDatum)`, via `tauChartCont_regOf`), `E8` (`e8_final`), `E9` (`e9`), `E10` (`UpperE10Final.e10`), `ETauReg`, `ECsubReg`, `E4bLobe`, `E8vi`; the assemblies A1 (`c12_regionII_vir`), A2 (`c11_first_site_vir`),
  A3 (`membership_final`), A4 (`UpperFinalA4.a4`, `UpperFinalA4.a4N`), A5 (`UpperA5FPFinal2.c14_window`, `c14_vacuum`), merged at one common parameter `P` by `UpperFinalAssembly`; `UpperFinalUncond.upperAssemblyConclusion` builds the record
  `UpperMainInputs`, which `spinless_upper_of_inputs` consumes. Also `smooth_env_one_virasoro`, the algebraic half of `cts:smooth-env` (3), `tip_match` (`pm:tip-match`), `cts:tip-shared` complete (`pair_drift`, `airyBC_id`, ...),
  `OuterStrip.outerS3`, `outerS4`, `dimension_le_of_phase_le`, `sharp_upper_of_family`. Scope: Virasoro only. The exact-CFU geometry reuses the lower side's CFU map (`LowerKedgeCfu.virV`), not Paper I's divided-difference chart (section 6).
- **W-P5**: design side at every weight (`Upper/Positivity/VacuumBumped`, `Upper/Assembly/BumpedDesignWindow`,
  `FoldTip/InstancesAllWeights`).
- **W-P6**: `theoremC15UpperInput_probW`, `ft_fixedWeight_all`, `corollary_two_four_all` (`Upper/Ramped/RampedBump*`). Optional:
  re-derive `rampedWindow_part` from `rampedWindow_part_gen` and `theoremC15UpperInput_prob` from the `probW` form.
- **W-T2w at `(2,1)`, SE3 (zero and offset forms)**: `twoSimpleZeroTransfer_all`, `theorem_two_five_all`, `theorem_two_six_all`,
  `wone_clark_two_level_boundary_all`, `se_crossing_corollary` (`TwoLevel/TwoZeroBump*`, `TwoZeroTransferW`, `WOneFiveClarkAll`,
  `SoftEdgeCrossingCorollary`; the offset form `se_crossing_corollary_offset`, `se_crossing_corollary_offset_bounded` in
  `TwoLevel/SoftEdgeOffsetCorollary`). Optional cleanups: drop the unused `prob.w = 1` from `twoZeroF_eq_windowMeasureNormK`,
  `twoZero_band_bound`, `twoZero_window_comb` (and delete the `_w` variants); re-derive `twoZero_regionOne_a/b` from the `_lower`
  versions; generalise `twoZero_lobe_small/near/bound`, `twoZero_far_bound`; make the `_w1` forms thin wrappers of the `_all`
  versions.
- **DU-G**: `ds:E` (a), (b) compact `F`, (c), `ds:farkas` (`Duality/`; `FarkasGeneral.ds_farkas_general` for every locally compact Hausdorff `Y` (existence and Carathéodory clauses via `OnePoint Y`, an ultrafilter vague limit regularised by Riesz-Markov-Kakutani and `ν = m/w`), with the compactness and symmetry clauses from `FarkasSubseq.ds_farkas`: symmetry clause by uniqueness of the vague limit, the paper's metrizable one-point compactification gives second countability, `C_0 >= 0`, Carathéodory clause on `X`, subsequence by a diagonal argument over a countable dense subset of `C(Y, R)`). Route: finite-dimensional separation plus Carathéodory and
  a vague limit along an ultrafilter (`RealRMK.rieszMeasure`), no `[0,1]` compactification. Optional re-derivations:
  `TwoLevel.constrained_strong_duality` as clause 3 of `theorem_E_a`; `FixedWeight.theorem_E*` and Virasoro
  `Duality.theorem_E_b/_c` from `theorem_E_b_compact(_empty)`; `Upper.Rigidity.exists_vagueLimit` as the `Y = R` case of
  `exists_vagueLimitAlong`; `Duality/Farkas`, `Duality/MeasureCompactness` are subsumed. Optional corollary:
  `T_F^{[infty]} = T_V(c~;F)` for compact `F` (from `theorem_E_b_compact`, `ds_LP_i`, `ds_LP_b_imp_a`).
- **PA1** (every fixed charge `0 < c~`, `12 S <= c~`): `compact_negative_mass`, `dsl_strip_fixed_a` (`_of_floorAt` for sources), `T_V_pos`, `theorem_primal`
  (`Duality/Primal/`); `dsl:strip-fixed` is complete (`dsl_strip_fixed`, `dsl_strip_fixed_common`).
- **PA2, one-level part** (`(H_w)`): `near_opt_isVagueLimit`, `one_level_clusters`, `one_level_near_opt_first_moment`, `one_level_near_opt_mass`
  (`Duality/Primal/{OneLevelClusters,OneLevelMass}`).
- **LP1, LP1b**: `ds_cay_*`, `ds_cont`, `ds_mom` (with `lagP_oddFam_sharp`: `C_w = (2+w)/(2 pi)`), `poly_compact`,
  `positive_ray`, `ds_LP_i/ii/iii` (`LP/`, `Measure/PolyGrowthExtension`; design `LP/LP1_DESIGN.md`).
- **SPIN-F** (`Spin/`): `spinS1a`, `spinS1b`, `spinS1c`, `spinS1d`, `spinS1e`, `spinS21`, `spinS22`, `spinS22b`, `spinS23`,
  `spinS24`, `spinS3`, `scalC1`, `scalC3`. Modelling choices of the S1-S2.4 skeleton: holomorphy in two variables is stated separately in each variable (no Hartogs in Mathlib); the derivative-bound clause of S2.4 (1) and the `T`-invariance remark of S1 (a) are omitted; `spinS24` gives the double telescope as a pointwise `HasSum` with the bidisc bound, not the paper's locally uniform convergence or its one-variable bound `8(1+4R^2) M_2 |b_L|^2`.
- **SPIN-S4** (`Spin/SpinS4*.lean`, 30 modules): all fourteen `s4:*` results are proved unconditionally. The twelve intermediate
  propositions `spinS4_2_1`-`spinS4_6_1` (`SpinS4_2_1`-`SpinS4_6_1` of `SpinS4Statements.lean`) assemble in
  `Spin/SpinS4Assembly.lean` into `spinS4_4_4` (`s4:4.4`) and `spinS4` (`s4:S4`); `spinS4_4_4_of_props`, `spinS4_of_props` are the
  modular forms. The Lean statements of `s4:2.3`, `s4:5.2` and the truncated inverse match `spinning_s4.tex` (`spinTruncInv` sums
  the outward `spinDeltaA`; `SpinS4_2_3` has `∀ C_x` outside the constants and the hypothesis `0 <= x_1`; `SpinS4_5_2` has chart
  endpoints `virasoroUChart n ((xi_* -+ r_0)^2/3)`).
- **SPIN-D** (`sd:R` done, `Spin/SpinDRPaper`; since PR 307 partial): `spinDM`, `spinDP`, `spinDSD`, `spinDW`, `spinDV`, `spinDA`, `spinDLP`, `spinDR`
  (the marginal Airy law; the concentration clause, the rates, the `sr:cor` consequences and the near-optimality premise are assembled in `SpinDRPaper.sd_R_paper`: Best next steps, item 1), and
  `dslReserve` (`dsl:reserve`,
  `d = 2` swap-invariant form) (`Spin/SpinD*`). The exponential `L^1` bound `spinTestClass_exp_L1_le_M2` replaces the paper's use
  of `spinnotes:S24` in `sd:V`, `sd:A`. Lean's `a >= 2` is the paper's `c >= 25`.
- **SLK** (`u`- and `s`-variable), **STAB** (`rem:thmBstab`; `se:3.1`; `se:terminal-stability` all clauses: `hbMultiI_expansion`, `hbCommonShift_lt_one`, `se_terminal_stability_boundary`; `Stability/{MultilevelBase,MultilevelExpansion,HbBoundaryCoord}`), **SR-COR**
  (masses, positions and barycentre): `Blowup/NormLimit*`, `Stability/`, `Upper/Rigidity/{SpectrumCorollary,ClusterBarycentre}`.
- **INT-T** (to its scope): `int_closed`, `cheb_explicit`, `ShellSetup.shell_inv`, `repair_identity_*`, `hankelDual_bound`, and at
  integer weights `weber_laplace`, `fourier_concentration_radial`, `hankelSonine_inv`, `hankel_repair` (constant `sonineRepairConst`)
  (`Integrality/`).
- **INT-1** (`int:atom`, `Integrality/{AtomBounds,AtomCell,Atom}.lean`): `int_atom_common`, `int_atom_cheb_explicit`,
  `int_atom_fixedWeight`, `commonSource_cardyDensity_lower`, `commonSource_counting_bound`, `atom_cell_step`; unconditional.
- **PM-0, PM-1, PM-2** (to their scopes, all labels partial; PM-1 includes the common-source `pmix:o1` lower half, `Mixtures/Source*.lean`): `Mixtures/` (designs `PM0_DESIGN.md`, `PM1_DESIGN.md`,
  `PM2_DESIGN.md`).
- **DU-F** (`se:cdual`, unconditional at every fixed charge): `TwoLevel/ConstrainedDualitySE.lean` (`se_cdual_fixedWeight`, `_fixedWeight_singleton`, `_floor`, `_common`, `_mixture`).
- **SPIN-M** (`sd:spinmoment` partial: the `k = 2` case of `sd:spinmoment-moments` in the dimension-gap case, unconditional): `Spin/SpinMoment*.lean`. The rest of Theorem SD-AG (joint Airy-Gaussian limit `sd:spinmoment-limit`, moments `k >= 3`, prescribed Clark/HB thresholds) and Corollary SD-AG' `sd:spinmoment-general` are **not planned for now**: they need the all-orders transverse hierarchy (`sd:log-transverse`) with weight-`(w+2k)` combs for every `k`, odd-moment control and moment determinacy, a large package that no headline needs beyond the second moment. `SpinMoment` is the `k = 2` case of the TeX hierarchy but uses the older Cartesian weight-five equation, and `SpinMomentVolterra` has kernel `(3r - t)/2`, not the logarithmic hierarchy's `I_1(t M_0)`: reuse its analytic estimates and Abel pairing, not that kernel as the general recurrence. If taken up, the recovery step is `abstract_recovery` at the two-zero windows (PM-T paragraph); general-parity Abel pairing, arbitrary-order transverse differentiation and the fixed-weight physical windows at weights `w + 2k` remain work.
  *Design for the remaining induction (review 2026-12-05, external; checked against `spinning_airy_moment_proof.tex`, TeX adopted):* (i) odd `k`: with `z = j/sqrt n` and `P_{k,n} = (eta_{k-1,n} + eta_{k+1,n})/2`, the positive measure `Xi_{k,n} = P_{k,n} + eta_{k,n}` has spin density `z^{k-1}(1+z)^2/2`, so `0 <= Xi <= 2 P` and `|eta_k| <= P` (`(1+z)^2/2 <= 1 + z^2`). Define `Xi` directly as the weighted pushforward with that density, not as a difference of measures: no signed Radon extraction and no `mu + sigma/C`; `abstract_recovery` applies to each vague limit of `Xi_{k,n}/b`, `b = (m_{k-1}+m_{k+1})/2`. The pairing `int U_{k,n} dP_{k,n} -> b int W` needs the odd test dominated by the even positive windows on fixed bands (`sd:spinmoment-combbounds`) and the far-bin estimate beyond; the odd window need not be positive. (ii) The recurrence `sum_{2e+l=k} (-s/2)^e/e! m_l/l! = b_k/k!` is solved by `m_{2h} = (2h)! s^h/h!`, `m_odd = 0`, by the finite binomial identity `sum_e (-s/2)^e/e! s^{h-e}/(h-e)! = (s^h/h!)(1/2)^h`, with uniqueness by triangularity (coefficient of `m_k/k!` is one); no generating-function theorem. (iii) Gaussian law: restrict the joint limit to `{u_i} x R`, divide by the node mass `omega_i`; the Taylor remainder bound `|t|^{2r} m_{2r}/(2r)! = (s t^2)^r/r!` gives `charFun = exp(-s t^2)`, and `Measure.ext_of_charFun` with `charFun_gaussianReal` (both in the pinned Mathlib; it has no Carleman or moment-determinacy theorem) identifies `N(0, 2s)`; countably many atoms give the product law, no disintegration. The same moment-to-characteristic-function step serves `lem:al-zero-height-gap` (`SignUncertainty/PLAN.md`). None of this makes the higher-order analytic estimates cheaper; it only fixes the shape of the induction if SPIN-M is taken up.
- **PM-4** (`pmix:duality`, every fixed charge in range): `Mixtures/{DualMajorant,ThermalSeparation,Primal,DualityLP,Duality}.lean` (`pmix_duality_common`, `pmix_duality_mixture`).
- **PM-2 consumer ports, `pmix:o1` comparison, `pmix:liminf` (conditional)**: `Mixtures/{SourceRigidity,SourceTwoLevel,O1Liminf}.lean` (`src_sigma_unconditional`, `src_two_level_exclusion`, `src_theorem_two_six`, `pmix_o1_component_comparison_unconditional`, `pmix_liminf_of_component_c0`); scopes in section 7.7.
- **FT-CC**: `FoldTip/ChartCompactness.lean` (`ChartCompactness`, `uT_bddAbove`, `subseq_extremal`, `chartCompactness_limsup_ereal`, `chartCompactness_limsup`, `chartCompactness_profile`); instances `FoldTip/HankelChartCompactness.lean` (`radialRigidity_to_chartCompactness` from Paper I's `RadialRigidityPackage`, `hankelPrescribed_chartCompactness`, `hankelPrescribed_liminf_lower` (`gt:7.5`), `hankelPrescribed_profile_rigidity`, `shellReduction_littleO`; no edit of `SignUncertainty/`) and `FoldTip/FixedWeightChartCompactness.lean` (`fixedWeight_chartCompactness` for any `FixedWeightProblem` and `HermiteBiehlerData`, `_limsup`, `_profile`, `_virasoro`, `_clark`).
- Earlier lanes: **A** (`O(1)` upper bound at `w = 1`, `Upper/Ramped/`), **B** (`Sigma_0`, `Sigma`), **C** (`N = 1`), **D**
  (bump at `w > 1`, P1-P4), **TL1-TL6** (two-level lane), **FT-0, FT-1, FT-2, FT-3..6** (`FoldTip/`; FT-H4b is listed above). Lessons kept: state the general lemma
  in its own file and re-derive the old declaration under its old name; state weight-one lemmas in an abstract-integrand form
  first (`rampedWindow_part_gen`). Open follow-ups of TL: the `integrable` field of `TwoZeroTransferData`; a shared core builder
  for `bootstrapHB_of_YVForWThr`/`_Clark` (about 200 duplicated lines).

### 2.3 Dependency edges and waves

Edges (a package waits for everything it needs; checked against the `\ref`s of each proof in the TeX at `80acaed64`):

```
FIVE-0 (done) -> FIVE-S (done) -> FIVE-L, FIVE-U (done at Virasoro) -> FIVE-W <- W-P5, W-P6 (done), PM-0b (done)        [headline 3]
DU-G (done) -> PA1 (done) -> {INT-4 (H_w done), DU-F (done), PM-4 (done)} ; PA1 + W-P5 -> PA2 one-level (H_w done) ; + FIVE-W -> PA2 rest  [headline 2]
SPIN-F (done) -> SPIN-S4 (done) -> {SPIN-Z, INT-S}                                        [headline 1]
SPIN-D (done) + Sigma (done) + W-P5 (done) -> SPIN-M (done: SD-AG second moment)                   [headline 1]
INT-T, INT-1 (done) ; SLK + W-P6 + DU-G -> INT-2 lower ; + PA2 -> INT-2 upper ; INT-1 + INT-2 + PA2 (+ FIVE-W) -> INT-3  [headline 1]
dsl:hb-mass (done) -> sd:R concentration clause (done) -> sd:R assembly (sr:cor, premise; done)       [headline 1]
INT-1 + INT-4 + SPIN-S4 + FIVE-U (all done) -> INT-S, INT-7                                        [headline 1]
PM-2 two-zero transfer (done) + ideal cutoff wrapper + AS1 real converse -> PM-3A                  [headline 4]
PM-3A + lemma_WR (done) + SLK node-data bridge + bl:norm(a), ds:E/LP -> PM-3R-leading       [headline 4]
HB bounded-offset lower theorem -> PM-3R bounded-offset clause (separate)                  [headline 4]
PM-3R-leading + ds:primal + bl:norm(b) -> terminal atom (PA2 subset) ; PM-3R-leading + terminal atom + common-source reserve-var port -> INT-2HB  [headline 4]
INT-2HB + repair inputs -> INT-3 HB gap ; PM-3R -> PA2 HB forms -> INT-3 cluster clauses                    [headline 1]
PM-S0 (independent) ; PM-3R + INT-2HB + PA2 + PM-S0 (+ INT-3, INT-4, FIVE-W) -> {HB1, PM-5}                 [headline 4]
W-T2w general m -> PM-T (pmix:hbphase, pmix:hbtap, general-m transfer)                     [coverage, off headline paths]
```

| wave | open packages | why |
|---|---|---|
| 1 | SLK rest (HB lower theorem; node-data bridge done), INT-T rest (real-weight `int:sonine`/`int:repair`), PM-1 rest; PM-S0 done | no open parent |
| 2 | INT-2 rest, PM-2 rest (FIVE-U done) | need wave 1 at most |
| 3 | FIVE-W | |
| 4 | PA2 one-level, INT-3 (gap part earlier), INT-S, SPIN-Z | SPIN-Z with `SpinZEnclosures` |
| HB lane 1 | AS1 real, ideal cutoff wrapper, PM-3A (all done); node-data bridge and HB lower theorem in parallel | independent of FIVE-U/W |
| HB lane 2 | PM-3R-leading (done for `CommonSource`; reserve-var port done) | leading lower input; bounded-offset clause separate |
| HB lane 3 | INT-2HB (done for `CommonSource`), PA2 HB forms | terminal atom subset first; no FIVE-W for leading HB reserve |
| HB lane 4 | HB1 (done for `CommonSource`), PM-5 | assembly of the clauses in Lean; `pmix:liminf` is done (`pmix_liminf_unconditional`) |
| - | W-T2w general `m`, PM-T | coverage; after the headlines |

A wave is an order, not a schedule; the HB lane runs independently of FIVE-W. INT-3's gap bound needs reserve and repair
(including the density-floor bound); its cluster and five-term clauses wait for PA2 and FIVE-W respectively.

### 2.4 Staffing and practice (owner decisions)

- 2026-11-28 (owner): SPIN-Z may keep the computer-assisted enclosures as the named input `SpinZEnclosures` for now; kernel-checked
  certificates are not on the completion path. `int:repair` / `int:sonine` at integer weights `w >= 1` are acceptable, since the
  main results use only integer weights; move to real `w` only if the change is easy (do not open a real-weight route for it).
- No time boxes; a stalled route is a ledger row, not a stop. At most three runs at once; launch only with at least 1.5 GB disk free.
- Since 2026-11-26 (owner): no new Sonnet lanes for proofs. Current practice: agy hydrogen-high runs (`gemini-4-hydrogen-high`), one fresh
  run per coherent package; Sonnet subagents only for docs and review. Agy drafts are checked against the
  paper before landing (as for every `from an agy draft, checked` commit).
- For each long lane (FIVE-*, SPIN-*, PM-*) five pushes adding results without moving the lane's headline force a direction
  statement.
- Shared files: the umbrella `FormalResearch/ModularBootstrap.lean`, `THEOREM_MAP.md` and this plan take targeted edits after
  merging `origin/master`; never apply an agent's stale umbrella or plan as a diff.
- Integration (route note): before calling CFT headlines verified, build `FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.TwoEdgeBootstrap` together (cross-paper imports).

### 2.5 Code to reuse

- In reasoner: `Complex/Montel` (`montel`, `montel_family`), `Analysis/Scheffe`, `Analysis/QualCompact` (`qual_compact`,
  `qual_compact_real`: Paper I's `lem:qual-compact`); `Duality/VagueCompactness` (`IsVagueLimitAlong`); `StripBand/StripPoissonRep`,
  `Complex/StripPoisson`, `Complex/HardyHalfPlane`, `Complex/HalfDiscCauchy`, `Complex/HalfDiscPoisson`, `Complex/SchwarzReflection`,
  `Analysis/VanDerCorput`, `Asymptotics/DyadicAbsorption`; Paper I's `SignUncertainty/Ct*`, `Fct*` stacks (section 6).
- External: `PrimeNumberTheoremAnd` (rectangle contour shifts `ResidueCalcOnRectangles.lean`, `norm_fourier_le_integral_deriv_div`;
  port selectively); `rmt-foundations-lean` (Herglotz/Stieltjes; Lean v4.35.0, needs porting to reasoner's v4.36.0; see the Lean
  skill's `references/mathlib-bump.md`); `HardySpace_formalization` (no licence file: reference only). Nothing found for
  two-variable `(h, hbar)` modular kernels, `int:cheb`, `int:sonine`. Mathlib after the pin: Poisson-Jensen (#42475), `besselJ`
  derivative recurrences (#42825, #43853), `dyadic_interval` (#45427 and follow-ups; an alternative for SPIN-Z certificates).
  Reasoner is on Mathlib v4.36.0 (`fc4f59e`); check which landed before that tag.

## 3. Not planned, and tier 2

| item | labels | reason |
|---|---|---|
| **INT-L**, lattice integrality | `int:lat-reserve`, `int:poinc`, `int:amgm-floor`, `int:lat-repair`, `int:int-spin` | conditional only on the SPIN-Z enclosures since QIprojects PR 323 (`4c9218fa3`): the band inversion `int:lat-repair` is proved in the TeX (Lagrange moment buffer + Neumann series on a weighted band measure; `int:poinc` now uses ordinary energy moments). Lean route: QIprojects `CFT/modular_bootstrap/notes/INT6_LEAN_PATH.md` (finite algebra, kernel interface, density-only repair, atomisation, assembly); packages 1 (finite algebra, `Integrality/FiniteAlgebra`) and 3 (density-only repair: Lagrange buffer and abstract Neumann series, `Integrality/BandRepair`) done; package 2 done (`Integrality/Kernel`: `int:K-def`, `int:K-bound`, `int:K-bound2`, and `int:poinc` (1)-(2) in `PoincareIdent` via the shared Poincare layer); package 4 (atomisation, `Integrality/Lattice`) done up to the repair; Poincare unfolding/crossing shared with SPIN-Z Part B: design `POINCARE_LAYER_DESIGN.md` (agy plan revised after an independent review, packages P1-P6c, about 1.8k lines; one generic common-shift Poincare theorem serves INT-5A (1)-(2), SPIN-Z `eq:L2`/`eq:L3` and `L.0b`(3); P1-P5 done, the generic theorem complete (`Poincare/{ChiralLaplace,BottomRows,RowIndex,CommonShiftInversion,Unfolding,CrossingContinuation}`); Narain two-temperature crossing done (`Spin/SpinZNarainCrossing`); P6a (INT-5A) and P6b (`eq:L3`, `Spin/SpinZH8{Poincare,Pairing}`) done; P6c (`mu_ref`, `Spin/SpinZRefCrossing`) done on the odd-Laguerre span, the full class conditional on `eq:L17`; 2.1d step (0) done (`Spin/SpinZH8Shift`)); `ShellSetup` takes the paper's general error budget (`int6Budget`); package 5 first step done (`Integrality/BandInverse`: the density-only band inversion `int:lat-repair`, `int:band-inverse`, `int:lat-r-bound`, crossing of the composite repair) and second step done (`Integrality/Lattice/Exterior{Bounds,Domination}`: near/far/inversion exterior estimates and reserve domination with explicit constants); step 3a done (`Integrality/Lattice/RepairLift`: lifted repairs and the per-shell `CellStep`); step 3b done (`Integrality/Lattice/ConditionalAssembly`: conditional Theorem INT-6, Virasoro and swap-invariant forms, `int:counting` proved); `int:amgm-floor` done (`Integrality/Lattice/ReserveFloor`); `int:lat-reserve` and Theorem INT-6 (`int:int-spin-eq`, attainment, swap-invariant form, Airy tower) done in `Integrality/Lattice/LatReserve`, conditional only on `SpinZSlackL8` (the slack `spinnotes:L8`, which implies `SpinZLowerBound`); INT-L is complete modulo SPIN-Z Part L (plan `Spin/SPINZ_PARTL_PLAN.md`, reviewed 2026-12-04) |
| `N = 1` reduction | `n1:P1` | physics bookkeeping (characters, `eta^3/theta_3`); Lean takes the reduced problem as the definition |
| numerical decimals | `0.4837...`, `0.2070524`, `1.2180230048`, `21.0680128515`, `c_0^* = -0.0713301`, `d_2^* = -0.3462493`, tables of `ctu:table` | numerical evidence; the closed forms are in Lean (`CtuTable`: `table_virasoro`, `table_ns`, `table_u1vir`, with jets only for `table_w3`, `table_w4`; c-centred columns `CtuTableCentred`) |
| explicit Bessel constants | `vlo:BesselConst` (`kappa_0 = 1/4`, `kappa_1 = 1`) | Lean's constants are existential; not needed downstream |
| vacuum-slack Theorem J | `int:Jslack` (alias of `vlo:J`) | used only by INT-L |
| unflavoured `N = (2,2)`, real weights outside `(H_w)` | main-text remark; `wone:ftlfw` for real `w` | `V = f_a * f_a` is not of Cardy type; real `w` can be revisited after PM-0 |
| five-term `c_0^*` clauses outside `(H_w)` | `ctu:scope` remark | out of the paper's scope |
| Theorem FQ (notes) | `fq:main` (`CFT/notes/five_term_quantisation.tex`) | a coefficient dictionary (jets -> five constants, both papers), not a Paper II result; the Virasoro constants are already Lean theorems (FIVE-0) and FJ (2) gives the read-off; its open abstract quantisation theorem (R558) is not a target |
| `O(c'^{-1})` upper remainder | `CFT/notes/five_term_remainders.md` (R561) | unverified candidate, used by neither paper |
| multiscale dyadic bootstrap and half-moment (tier 2) | withdrawn from the papers (QIprojects `3b6c1ace1`): `ctl:dyadic` is now the top-scale statement, `ctl:dyadic` (former `ctl:half`, removed in QIprojects `5286547c2`)/`ctl:dyadic` (former `cts:half`, removed in QIprojects `5286547c2`) removed | not needed |
| **LP2 rest** (tier 2) | `dsl:reserve` for general `d` (label stays partial) | its only headline use, `int:cont-spin`, needs the `d = 2` swap-invariant Virasoro form, which is `dslReserve`; the other citations are a remark in `dual_spectrum.tex` and INT-L |

## 4. On master: headline declarations

Unconditional, pinned axioms. "Scope" is the Lean statement's scope, sometimes smaller than the paper's.

| result | TeX | Lean headline | scope |
|---|---|---|---|
| Lower bound `T_V >= T_* - C` | `wone:genlower`(1), `vlo:J` | `fixedWeightLowerBoundInput_of_problem` | every `(w,Q)`; zero vacuum slack (W4 shape) |
| `O(1)` two-sided law, exact-gap crossing measure | `ds:E1`, `ctu:O1` (first inequality) | `theoremC15UpperInput_probW`, `corollary_E1_all`; `w = 1`: `virasoro_corollary_E1_unconditional`, `n1_corollary_E1_unconditional`, `theoremC15UpperInput_prob` | every `(w,Q)` |
| Two-term law, `o(c^{1/3})` | `ds:E1` | `virasoro_corollary_E1_littleO_unconditional`, `thresholdUpperLittleO_prob` | weight one |
| Property (P), `Sigma_0`, `Sigma` | `sr:P`, `sr:Sigma0`, `sr:Sigma` | `designPropertyP_probW`, `sigmaZero_unconditional_probW`, `sigma_unconditional_probW` (and Virasoro, `w = 1` forms) | extremal measures, every `(w,Q)`; `f = 1` designs, far-first-site family omitted; the vague limit for every `Gap` sequence is `sr_Sigma_gap_fixedWeight` |
| Tip blow-up, Theorems C, R1-R3 | `bl:T`, `rig:R` | `proposition_T_of_problem`, `concrete_blowup_theorem_R3_general`, `rig_R_rates` | every `(w,Q)` (`Att` a hypothesis, as in the paper) |
| Crossing sum rule, duality, exact-gap measure | `fw:*`, `ds:D1`, `ds:M`, `ds:E`, `ds:farkas` | `theorem_fwC_unconditional`, `theorem_E_a`, `theorem_E_b_compact`, `theorem_E_c_reserve`, `ds_farkas_general` (`farkas_separation_general`, `farkas_finite`, `ds_farkas`) | every `(w,Q)`; (b) under `0 < T_V`; `ds:farkas` for every locally compact Hausdorff `Y` (compactness and symmetry clauses: metrizable one-point compactification), index type `I : Type` |
| Primal attainment | `ds:primal`, `dsl:strip-fixed` | `theorem_primal`, `dsl_strip_fixed` (`dsl_strip_fixed_a`, `dsl_strip_fixed_a_analytic`, `dsl_strip_fixed_b`), `dsl_strip_fixed_common` | `(H_w)` and common sources (rebased mixtures); every fixed charge `0 < c~`, `12 S <= c~`; analyticity clause of `ds:primal` replaced (5.1) |
| Theorem LP | `ds:LP`, `ds:cay`, `ds:cont`, `ds:mom`, `dsl:poly-compact`, `dsl:positive-ray` | `ds_LP_i`, `ds_LP_ii`, `ds_LP_iii`, `ds_cay_iff`, `ds_cont`, `ds_mom`, `poly_compact`, `positive_ray` | `(H_w)` |
| Clark curve, `se:3.2` | `gt:2.1`, `wone:genlower`(2), `se:3.2` | `concrete_two_level_theorem`, `theorem_W1prime_two`, `A2star_lipschitzOn` | every `(w,Q)` |
| Corollary 2.4, Theorems 2.5, 2.6, T2, Clark boundary, `se:3.3` | `gt:2.4`-`gt:2.6`, `ut:T2`, `wone:clark`(c), `se:3.3` | `corollary_two_four_all`, `gt_2_4_a_fixedWeight`, `gt_2_4_b_fixedWeight`, `gt_2_4_a_src`, `gt_2_4_b_src`, `gt_2_4_a_mixture_full`, `gt_2_4_b_mixture`, `theorem_two_five_all`, `theorem_two_six_all`, `twoSimpleZeroTransfer_all`, `wone_clark_two_level_boundary_all`, `se_crossing_corollary`, `se_crossing_corollary_offset` | every weight; two-zero designs `(2,1)`; `se:3.3` zero and compact offsets |
| Normalisation limit, stability, clusters | `bl:norm`, `rem:thmBstab`, `se:3.1`, `se:terminal-stability`, `sr:cor` | `airy_blnorm`, `clark_blnorm`, `hb_blnorm`, `airy_stability`, `clark_stability`, `terminal_stability`, `clark_stability_kappa2`, `tendsto_clarkKappa2_atTop`, `hb_stability`, `hbMultiI_expansion`, `hbCommonShift_lt_one`, `se_terminal_stability_boundary`, `hb_blnorm_s`, `airy_blnorm_s`, `clark_blnorm_s`, `cluster_mass_tendsto`, `cluster_mass_tendsto_open`, `cluster_position_tendsto`, `cluster_position_linear`, `crossing_cluster_mass`, `crossing_barycentre_diff_tendsto`, `single_level_ratio`, `log_degeneracy_asymp` | see section 7 rows |
| Fold-tip instances (Paper I's FT) | `ft:FT` | `ft_fixedWeight_all`, `fw_foldTip_hypotheses_all`, `ft_virasoro`, `ft_n1` (and the abstract theorem `ft_FT_paper`, FT-3..6) | C1-C4, C5a-C5c (Airy level) at every `(w,Q)`; the abstract theorem gives (C1)-(C5d) at its hypotheses |
| Five-term constants | `cts:langer`, `cts:phaselock`, `cts:main`, `pm:tip-match`, `cts:tip-shared` | `comb_minimum_virasoro_c0Star`, `g3Out_eq_g3Vir`, `gamma0_eq_gamma0Of_out`, `tip_match`, `airyLinearMoment`, `airyBC_id` | Virasoro |
| Five-term lower half | `thm:spinless-expansion`, `cts:lower-main` | `spinless_lower_of_inputs`, `spinless_expansion_physical` | Virasoro, unconditional; remainder `-C c'^{-1}` (Lean `c` is the paper's `c'`); the `c`-centred form is `spinless_expansion_physical` |
| Five-term upper half | `thm:spinless-expansion`, `cts:transfer` | `five_term_upper_vir_uncond`, `spinless_expansion` (both inequalities) | Virasoro, unconditional; remainder `+C c'^{-1} log c'`; the `c`-centred form is `spinless_expansion_physical` |
| Continuous spin | `spinnotes:S3`, `sd:*` | `spinS3`, `spinDSD`, `spinDA`, `spinDR`, `spinDLP` | `a >= 2` (`c >= 25`) |
| Mixtures, integrality tools/obstruction | `pmix:*`, `int:*` | `MixtureData.pmix_o1_mixture`, `pmix_vac_f1`, `twoSimpleZeroTransfer_src`, `int_closed`, `cheb_explicit`, `int_obstr_a`, `int_obstr_a_primal`, `pmix_duality_common`, `src_sigma_unconditional`, `pmix_o1_component_comparison_unconditional` | see section 7 rows |
| Exponentially small integrality gap, Airy rigidity and cluster clauses of the integer optimisers | `int:main` | `int_main_gap`, `int_main_gap_src`, `int_main_gap_dominated`, `int_main_gap_mixture`, `int_main_clusters_src`, `int_main_cluster_mass_equiv_src`, `int_main_clusters_mixture`, `int_main_cluster_mass_equiv_mixture`, `int_main_rigidity_src`, `int_main_rigidity_mixture` | `(H_w)`, every `CommonSource`, Laplace-positive signed source and positive finite mixture (original parameter); five-term corollary at `(H_w)` (`int_main_five_term`) |
| Theorem PM and Corollary PM-S | `pmix:main`, `pmix:dominated` | `pmix_main_complete`, `pmix_dominated_complete` | every positive finite mixture, every Laplace-positive signed source; quantitative rates are `rig_R_rates_{mixture,dominated}`; the `pmix:D1` shrinking-window remark and `C_vac > 0` are not formalised |

## 5. Scope caveats, hypotheses and paper findings

### 5.1 Scope caveats (so nobody cites a Lean statement as the paper's)

- `FixedWeightProblem` is integer `w` with a product `Q`; "every `(w,Q)`" means that class. Real `w`, mixtures and unflavoured
  `N = (2,2)` are outside it.
- `ds:E`: (b) carries the extra hypothesis `0 < T_V` (discharged by `T_V_pos` or the lower bounds); statements over
  `DualSetupCore`; every "has a subsequence" step is along an ultrafilter `<= atTop`; the Laplace-integrability hypothesis of (c)
  is not needed (it follows from `h in L^1(sigma)` via `w_* <= h`). Since PR 299 the paper's `ds:E` attains the reserve at the
  endpoint even with zero residual budget: check `theorem_E_c_reserve` covers that case. `corollary_E1` and `ds:E1` give a
  crossing measure with gap exactly `T_V`; atomicity comes only from `theorem_primal`.
- `ds:primal`: done (all clauses (a)-(d) and `0 < T_V <= T_F < inf`) in the paper's class `(H_{w,lambda})` for any finite signed Borel
  `lambda` on `[0, S_lambda]` (`Duality/Primal/DominatedSource`, `DominatedCrossing`, `DominatedAttainment`, `DominatedPrimal`:
  `DominatedSource.theorem_primal_dom`, `theorem_primal_dom_empty_atom`), and separately for `FixedWeightProblem`, `FloorData.At`,
  `CommonSource` and `MixtureData` (`PrimalFull`; rebased `a'` for mixtures): `T_F ∉ F`, the finite active set `F_act` with
  `T_{F_act} = T_F` and the same attaining measures (`ActiveAndDisjoint`), every normalised strictly feasible minimising sequence
  converging uniformly on the closed strip and in `M` (`SequenceConvergence`), and `AnalyticOnNhd ℝ g_* (Ioi (-a))`.
  Cleanup, not blocking: the parallel `DominatedSource` API (`TestClass`, `gVac`, thresholds, `DominatedWeight`, `DominatedJets`, `DominatedFloorSeries`) could be derived through `DominatedSource.toShiftSource` as the Laplace, crossing (b) and amplitude lemmas already are, no
  `constrainedThresholdS_empty` for the `ShiftSource` scopes, real-axis identity of the strip continuation not a headline conjunct.
- `TheoremC15UpperInput prob` is the `O(1)` upper half `T_V <= T_* + D_+`; its name and docstring (`FixedWeight/OptimalMeasure`)
  cite Theorem C15 / `thm:fixed-weight-expansion`, which are five-term statements. It remains a hypothesis of
  `corollary_E1`, `corollary_two_four_of_upper`, `ft_fixedWeight_H3`, whose `_all` instances discharge it.
- `TwoSimpleZeroTransfer prob` is a theorem at every weight (`twoSimpleZeroTransfer_all`); the `_of_T2` forms keep it as a
  hypothesis. `designPropertyP_*`, `Sigma` are for the extremal measures with the far-first-site family omitted (the TeX keeps
  its `f >= 2` Step 6 with an internal note); the Lean designs carry a bump also at `w = 1`.
- `gt:2.1` is for weakly feasible tests (`g_vac >= 0`), not for measures with vacuum slack.
- `windowOptimum*` (`TwoLevel/WindowOptimum*`, 1.7k) proves a qualitative window optimum with decay `K^{-1/15}`; the paper no
  longer states it (the former Proposition 2.3; `pmix:rigidity`(c) is the current statement).
- `wone:ftlfw` (since PR 299) no longer assumes W4 and allows normalised vacuum slack; Theorem W1'(1), W1'(2) and J are its
  corollaries. Lean's `FixedWeightLowerBoundInput`, `theoremFTLFW_W_of_YVFor` have the W4 shape, now a special case.
- Named input structures that are still hypotheses somewhere: `DesignPropertyP` for non-design families and the computer-assisted certificate structures `SpinZEnclosures` and `SpinZAuxEnclosure`. `UpperMainInputs` (and the derived `SharpUpperFamily`) is no longer a hypothesis at Virasoro (`upperAssemblyConclusion` builds it) and stays the interface for FIVE-W. Proved inputs that earlier plans listed: `MehlerOddMomentInput`,
  `BesselI0Asymptotic`, `BesselComplexExpansion`, `SDVAmplitudeInput` (design combs), `ShiftSumEstimate`, `TwoZeroIdealApprox`,
  `DesignTailBounds`, `TwoSimpleZeroTransfer`.
- Spin skeleton: `SpinS22b` as first stated used the Bochner slice integral (0 where the paper's `S_d = infty`), stronger than
  the paper; it is restated with slice integrability (the paper's statement) and proved. Satisfiability of the remaining SPIN-F
  `Prop`s is not checked.
- `teb:quant_c1` normalisation (checked against `G_N := h_N/||h_N||_1`): the Lean target `airyExtremal = -Ai^2/(u-a_1)` is
  normalised by its `L^1` mass (`quantC1C_lo = (2 quantC1Mass)^{-1}`), and `quantC1KappaStar = Ai'(a_1)^2/(16 quantC1Mass)` is one
  quarter of the paper's `kappa_* = |G_N'(a_1)|/4`: weaker, enough for every Lean consumer (they use `kappa_* > 0`). The Clark
  instance's `kappa_*`, `C_1` come from compactness (not the paper's effective constants).

### 5.2 Paper findings

Open (wording or hypotheses the Lean records; no stated result found false):
- `H_adm` (`constant_term_slit_strip.tex`, `cts:s4`): the Cauchy step needs only `|H| = O(|1+z^2|^{-(1-eps)})` (the paper's `a_infty > 1/2` is
  stronger; the minimum is unchanged); `comb_regularisation` holds for every `eps` in `(0,1)` with constant `25 alpha_C` (the paper states
  `eps < 1/2`). The `ctu:J-quad` estimate now uses the Lean square-root argument with `C = 25 alpha_C` (QIprojects `fd9791c7a`); the paper keeps
  `eps < 1/2` for the detuning clause (argument bounds). The class is left at `a_infty > 1/2`: weakening it changes no minimum and serves no consumer.
  The uniqueness sentence of Lemma C3(2) is needed only for existence of `G_outer` in the datum's form.
- `ut:T2`/`pmix:rigidity`: since the 2026-11-29 audit the proofs of `pmix:rigidity`(c) and `int:hb-reserve` use two-zero designs only
  (real-cardinal pairings; direct reserve proof); the `(m_0, m_0-1)` HB taper and general `m` are off the headline paths (W-T2w, PM-T).

Resolved in the TeX (kept so they are not re-raised): `pmix:crossing`(b): `|h_0(-alpha)| <= 2` was already derived in FW-M(3) (`|B| <= 1` on `|Im b| <= 1/2` by `cmb:K1`(a), `|sech^2(pi b/2)| = cos^{-2}(pi y/2) <= 2` on `b = iy`, `y <= 1/2`; Lean's `RampedSource` does the same); PM.3(b)'s proof now spells the two factors out (Lean keeps it as the hypothesis `hb` of `comb_term_le`, discharged in `k7_src`); Proposition T states that `Phi_j` lives on the window `s > -xi_*/eps_j` and is extended by `0` (the Lean cutoff `Ioi (-xiStar c'^{2/3})`); `cts:dth0` says `arg` is the continuous determination (`-> pi/4` at `x = xi_*`; `3 psi` exceeds `pi` once `psi > pi/3`); the Lemma C3(2) step "`R` is outer" is justified by a Herglotz point-mass argument (so the outer claim stays; Lean's `R^{-1/2}` route is an alternative); Theorem T2's proof names the bump hooks `1 <= R_bump <= C_p`, `R_bump <= 1 + C'/c'` (`bumpComb_ofReal`); `cts:rosc-uncond`(1) says `ctl:pass2` is proved later and is independent of (2)-(4) (all QIprojects `agents/p2-review-fixes` `c4a090700`, 2026-12-02; no stated result changed, no CORRECTIONS line); the proof of `pmix:rigidity`(b) now spells out the uniform `D_2` transfer through `pmix:rebase`(b) and the positive-mass argument (attaining measure at `B_n`, counter-sequence), and Step 5 says the exclusion tests come from `ds:E`(b) (infimum of strictly feasible thresholds); `int:cont-spin` cites only `int:cheb2d-explicit` (QIprojects `agents/p2-review-fixes`, 2026-12-02); `thm:spinless-expansion` and `thm:fixed-weight-expansion` now state the lower remainder `-C_- c'^{-1}` as `cts:lower-main`, `cts:transfer` and `ctu:main` do (QIprojects `65fc9f075`; Lean's lower half had it already; the main-text display keeps the weaker `O(c'^{-1} log c')`);
  `cts:airy-sum-zero` proof now runs over the true zeros `b_k`; the C11 (3)
proof no longer claims K7 "applies verbatim" (it uses the decay bound of the five-piece deformation, `fwM_of_decay` and the vacuum
identity); `bl:norm` now states the interior condition (`s(T_j)` bounded above), which Lean's `T_j <= Delta_{c'}(-K)` encodes;
FIVE-S: the `min(r^{1/2-j}, (1+x) e^{-pi x})` forms were false at the tip (CORRECTIONS row); PM.1(c) needs the reverse window
`|u_n| <= R => |u_{n'}| <= R+1` (now in the TeX); PM.3(a) does not use `V_mix/K -> lambda({0}) > 0`; K.2(2) and L.4(b) (PR 294);
the false `M_{e^{0.5}}` modulus bound and the K.3 hypothesis beyond `0.015` (PR 290). Checked with no finding: W-P6 (the tail
estimate between `xi_* + r_p` and `xi_* + 1/2` is `c_1` depending on `r_p`, `K_b`), PM-1, PM-2 (normalisations
`F^{(w,1)}/F^{mix} = 1/A(xi_*)`, exponents `2 gamma/3 - 1/6`), `cts:g3-gamma0`, the `int:cheb` filtered constants
(`||V_L||_1 <= 6 pi`, `||K_j||_1 <= 3 pi/N'`, contraction `7/16`, `96 pi < 320`).

### 5.3 Lean targets changed between `0932a6c6f` and `80acaed64`

Applied in the rows above; listed so existing Lean statements are checked against them. (PR 307's changes are applied and no
longer listed; git has them.) Labels: `spinnotes:K3` left the paper; new `sd:spinmoment`, `spinnotes:L3a`, `spinnotes:L8a`; no
label cited by this plan, `THEOREM_MAP.md` or `docs/lean_status.md` disappeared otherwise (`cts:Kedge-signed` is new inside C6).
- *Five-term lower (PR 313), matched by Lean (FIVE-L):* `cts:lower-main` first display, `cts:transfer` (lower half) and `ctu:main` (lower half)
  are `-C_- c'^{-1}`; Lean has it at Virasoro (`spinless_lower_of_inputs`). C7 (4) is `virasoro_combined`: `O(c'^{-1} eta_R + c'^{-4/3})` at every
  good radius, no `1_{E_un}` term, no pass-1 hypothesis, vacuum term normalised `gVac/(2 pi cardyNorm)` (the former `LowerCombined` used the
  unnormalised `gVac/(2 pi)` and is deleted). C7b `ctl:pass2` is `lowerPass2_of_chart`; C8 `cts:boas` is `>= -O(c'^{-4/3})`; C8a `ctl:freeze` is
  `boas_freezing_estimate` (centre-averaged). C6 gains the signed estimate `cts:Kedge-signed` (`virasoro_kedge_signed`); `cts:phic-exp` is derived
  from FJ (2) (`fj_inverse_chart`). The structure `LowerMainInputs`, `LowerPassOne`, `lower_pass_upper`, `LowerPhaseStatement`,
  `lowerPhaseStatement_of_sharp`, `delta_best_ge_of_phase` and `spinless_lower_of_phase` are deleted; `lowerFirstGood_of_chart_on_band` and
  `pass2_exponents` are proof steps of no current statement. Upper side: C10-C15 statements unchanged (the C15 proof now reads the coefficients
  through FJ (2)); `UpperMainInputs` unchanged.
- *Unchanged Lean targets:* `thm:spinless-expansion` (upper side `C c'^{-1} log c'`), `thm:fixed-weight-expansion`, all `ctu:*` other
  than `ctu:main`, `cts:edge-hankel`, `cts:smooth-env`, `cts:tip-shared`, `pm:tip-match`, C11-C14, `rem:corL`, `int:*`, `s4:*`,
  `rem:thmOloc`, `spinnotes:S*`, `scal:*`, `sd:*` except a wording pointer in `sd:R` (to SD-M2), every fold-tip statement.
- *Spin:* new `sd:spinmoment` (SD-M2; SPIN-M). Integer spin (PR 311, SPIN-Z only, no Lean yet): K.1 for every `b_t > 0`
  (collar by continuity); K.3 and the explicit real collar moved to the note; K.4 loses its real-collar clause and gains the
  effective coefficient `12 C_1^new` and the trial-radius slit envelope; new L.3a (tip averaging), L.8a (normalised Airy profile,
  sharp-cutoff total-variation limits); L.5 for a bounded cutoff range; L.6 trimmed to the box statement; L.7, L.8 restated.
  `SpinZEnclosures` fields rewritten in row SPIN-Z.
- *Notation and imports:* `kappa_+-` -> `c_0^+-` in the main text (Paper I constant terms; no Paper II Lean name uses it); Paper I's
  TeX no longer imports Paper II (no effect on Lean: Paper I's Lean still imports `ModularBootstrap.FiveTerm.LowerGood*`,
  `LowerDyadic`, `ConcreteBootstrap`).

### 5.4 Lean targets changed by QIprojects PRs 316 and 318 (`cd5ef94f`, 2026-11-29)

- *Spin (PR 316):* Theorem SD-M2 became Theorem SD-AG (`sd:spinmoment`): joint vague limit `mu (x) N(0, v_*)`
  (`sd:spinmoment-limit`, now the joint law), every fixed moment (`sd:spinmoment-moments`), also at prescribed Clark/HB
  thresholds; Corollary SD-AG' `sd:spinmoment-general` (fixed integer weight, signed compact vacuum source). Removed sub-labels:
  `-ratio`, `-endpoint`, `-pair`, `-B`, `-Cardy`, `-HC`, `-Vtail`, `-reduction`, `-signed`, `-volterra-limit`, `-window-pair`.
  SPIN-M's `spinMoment_vagueLimit` is the `k = 2` case of `sd:spinmoment-moments` (same hypotheses: dimension gap, no uniform
  `B_n` bound), so `sd:spinmoment` is partial; the rest is not planned for now (row SPIN-M). Cleanup at the next Spin rebuild: the docstrings of `Spin/SpinMoment{,Comb,Endpoint,Pair,Volterra}.lean` still cite SD-M2 and its removed sub-labels.
- *Mixtures (PR 316):* PM-S0 `pmix:floor-criterion` now also states a two-sided coefficientwise comparison
  (`pmix:two-sided-source`); the floor clause used by `FloorData` is unchanged. PM.13 `pmix:jets` adds strict concavity of
  `j(w, A)` on normalised amplitudes (not planned: no Lean user).
- *Paper I (PR 318):* new `thm:airy-product`, `cor:airy-kernel-testing` (`CFT/common/airy_poisson.tex`) and
  `cor:al-contact-recovery`; no Paper II Lean target changed.

## 6. Boundary with the Paper I session, and the fold-tip interface

- Paper I owns `SignUncertainty/`, `CohnElkies/`, `TwoEdgeBootstrap/`, `Special/Airy*`, `Complex/`, `Analysis*`, `Asymptotics/`
  (plan `FormalResearch/SignUncertainty/PLAN.md`). Paper II imports `TwoEdgeBootstrap` (`teb_bootstrap_part1`), `Special`, `CohnElkies` (3 import lines) and 41 distinct
  `SignUncertainty` modules (count of distinct `import FormalResearch.SignUncertainty.*` lines under `ModularBootstrap/`) and
  edits none of them. Examples: `CtOuterBoundary`, `CtOuterGen` (`FiveTerm/StripOuter*`, `StripInverse`), `AiryEtaUnfold` (`LowerPass2Main`; also the unimported `LowerGoodMain`), `CtWindowOrth` (`LowerRoscOrth`, which reaches
  `CtDyadicCombined`, `CtBoasMeasurable`, `FctVacuumField`), `CtChartIft`, `CtChartIntegral`, `FineOrderSignedDiv` (FIVE-U), `CtDyadicRadius`, `CtDyadicArea`, `CtHalfDiscPoisson`. If Paper I changes any module in this closure, Paper II rebuilds from there
  (`FiveTerm/Lower*`, `Upper*`, `StripOuter*`, `StripInverse`). The recalled results of 7.10 map to Paper I's Lean there.
- **Paper I's CE lane (`lean-p1-cemh`, not yet on `master`).** It generalised `FctVacuumBudget`, `FctVacuumField` and `FctPhysicalBudget` in place (statements kept; `vacuum_integral_fieldK` stays as a wrapper; the branch changes these three files by about +300/-53 lines), and
  these are in `ModularBootstrap`'s import closure through `CtBoasMeasurable -> FctVacuumField` (reached from `LowerRoscOrth -> CtWindowOrth -> CtDyadicCombined`), so `ModularBootstrap` recompiles downstream of `LowerRoscOrth` after the merge. The branch also drops a duplicate
  `Mixtures.Duality` import from the umbrella `FormalResearch/ModularBootstrap.lean`, a file `master` edits too. Paper I's session intends to move `tau0_measurable` to a leaf module to cut the `FctVacuumField` edge (stated by that session; not yet in its plan file).
  Paper II makes no edit for this; before the merge, build `FormalResearch.SignUncertainty FormalResearch.ModularBootstrap FormalResearch.TwoEdgeBootstrap` together (2.4).
- Paper I's M5 plans to refactor the Virasoro `ArcBounds`/`QuadratureBounds` for the Hankel TE.3 instance;
  `FixedWeightBand/BootstrapW*` already generalises them to every weight `w`, and the Hankel instance should start from that
  pattern. Paper II does not refactor `ConcreteBootstrap/` or `TwoEdgeBootstrap/`.
- Langer charts and Mellin strips are separate objects (Paper I: Hankel/Bessel density, `gt:7.7b/c/p`, `SignUncertainty/
  MellinStrip*`; Paper II: Virasoro comb density, `Ramped/LangerTau*`, `FixedWeightBand/Mellin*W`). No duplication.
- **Fold-tip.** Theorem FT is Paper I's (Section 4, `fold_tip_universality.tex`, `fold_tip_two_edge.tex`, `fold_tip_instances.tex`);
  its Lean code is `ModularBootstrap/FoldTip/` because Paper II's instances use it. FT-0..FT-2 are done (import
  `TwoEdgeBootstrap`, edit nothing there; `TwoEdgeBootstrap/FoldTipSeed.lean` serves only Lemma L and is unused). For Paper II's
  instances C1, C2, C3 (`O(1)`), C5a, C5b and C5c are proved by other routes and FT reuses those proofs (no refactor of Prop T,
  Theorem R or `Sigma` through FT: about 8k lines at stake for little gain).
- **Agreed interface** (`SignUncertainty/PLAN.md` section 5): `HermiteBiehlerData` lives in `SignUncertainty/HermiteBiehlerData.lean`;
  the base structure `ChartCompactness` is owned by this lane (FT-CC); Paper I's TE.0' converter into it is done. `ChartCompactness` and its concrete instances are on master (Paper I's `CeShellReductionProved` imports `FoldTip.HankelChartCompactness`): `FoldTip/HankelChartCompactness.lean`
  (Paper I's Hankel multilevel problem; `radialRigidity_to_chartCompactness` converts Paper I's `RadialRigidityPackage` without
  editing `RadialRigidity.lean`; `shellReduction_littleO` is the `o(d^{1/3})` shell reduction at all levels; Paper I's `O(1)`
  `shellReduction_proved` is unconditional) and `FoldTip/FixedWeightChartCompactness.lean`
  (Paper II's fixed-weight problems). Paper I's `lem:qual-compact` is in Lean (`Analysis/QualCompact`: `qual_compact`,
  `qual_compact_real`); Paper II's `compact_negative_mass` is not re-derived from it (it assumes pointwise convergence off one
  compact set, not local `L^1` convergence); use `qual_compact` for `bl:norm`-type needs (FT-3..6 uses `qual_compact_real` in `ft_L2`).
- Paper I does not plan Lemma WP, Lemma WR or `teb:quant_c1_near`; here Lemmas WP and WR are done (FT-H4b; general real entire `N` in FT-3..6) and `teb:quant_c1_near` is FIVE-W.
- **Reverse imports.** Paper I's Lean imports Paper II files: `CtDyadicRadius` imports `FiveTerm/LowerGoodCircle`, `LowerDyadic`;
  `CtDyadicArea` and `AiryEtaUnfold` import `FiveTerm/LowerGoodArea`, `LowerGoodWtilde`; `HankelQuantC1` imports `ConcreteBootstrap/QuantC1Airy`, `AiryDiscBounds`; `HankelBootArc` imports `ConcreteBootstrap/ArcBounds`, `AiryDiscBounds`;
  `HankelBootLine` imports `ConcreteBootstrap/QuadratureBounds`; `HankelBandParams` imports `StripBand/BandReduction`; `EuclidRadialFourier` and `HankelBesselNat` import `Upper/Membership/HankelFormula` and `Upper/Hankel/BesselJNat`;
  `CeShellReductionProved` imports `FoldTip/HankelChartCompactness`; and `Special/AirySiteMain`, `AirySiteCurve` import `FiveTerm/UpperTipMatch`, `UpperPairTaylor`.
  Edit these only in place with their statements kept, and rebuild `FormalResearch.SignUncertainty` after any change.
- **Shared fine-order lemmas (since PRs 312-313).** FS.1 `fs:half-cubic`, FS.2 `fs:circle`, FJ `fj:lemma` are printed once, in the
  Paper I supplement (`CFT/common/fine_order_*.tex`), and both papers' lower proofs use them (Paper II via `\plainpartref` to the
  companion supplement). One Lean copy, phase-free, in a shared file (FS.1 is in `SignUncertainty/FineOrderSigned*.lean`; FS.2 and FJ are
  to follow there or in `Asymptotics/`; record the choice in both plans). Since QIprojects PR 322: FS.2's taper is `(1-w^2/A^2)^m w` for any fixed `m >= 2`, applied with `m = 12` and the ordinary angular cutoff `2c^{-1/12}` (the refined top-scale cutoff is withdrawn from both papers); Lean's Hankel instance uses `m = 2` with the refined cutoff (`ctBandData_small`), a stronger statement by the old route, so a phase-free Lean FS.2 should take general `m`. New shared FS.3 `fs:osc-defect` (signed oscillatory Airy defect on a good circle, `fine_order_circle.tex`): Lean has instances (`airy_halfdisc_rosc` in `SignUncertainty/CtRoscUpper.lean`, the Virasoro `FiveTerm/LowerRosc*`), not the shared lemma. FS.2's proof already exists inside Paper I's
  `ct_dyadic_radius`; extracting it and re-deriving `ct_dyadic_radius` is the first step. Paper I's `ct_lower` is log-free (shared FS.1 and exact-phase Fejér positivity).
- **Five-term lower bound: shared analytic cores** (`SignUncertainty/PLAN.md` section 5, item 7). FIVE-L and Paper I's F1 are
  one mechanism for two phases; phase-free cores have one copy. Here: `LowerBoasResidue` (`boas_residue_zero`,
  `rect_boundary_zero`), `LowerDyadic` (`markov_select`, `dyadic_term_le`), `LowerGoodCircle` (`lowerGoodSet`). Paper I:
  `CtHalfDiscPoisson`, `CtFejer`, `CtSd*` (`sd_eval`), `CtCfu*`, `CtMorse*`, `CtDyadicArea`, `CtDyadicRadius`, and the shared `Complex/HalfDiscCauchy` (`halfDisc_cauchy`), `Complex/HalfDiscMoments`, `Complex/HalfDiscPoisson`
  (upper half-disc; this lane's `FiveTerm/HalfDisc*` is the right half-disc, a different object), `Asymptotics/DyadicAbsorption`.
  Paper I's `ct_lower` is unconditional and log-free (`FineOrderSigned*`, `CtWindowSigned*`, `CtBoas{Mollify..ExactAssembly}`); the log-form
  stack (`CtScale*`, `CtHalfMoment`, `CtBoas{Concrete,Rates,Total,Final,Eventual}`) is deleted, and Paper II's lower route never needed it (PR 313); `CtWindowOrth`, `CtWindowSigned*`, `CtWindowCfu`, `CtWindowSub` remain, and Paper II's
  `LowerRoscOrth` imports `CtWindowOrth` (and through it part of Paper I's Boas stack, `CtBoasMeasurable`).
  Any new shared core goes to whichever lane needs it first, which records it in both plans.
- **Five-term upper bound.** FIVE-U (done) builds its exact-CFU geometry on the lower side's CFU map (`LowerKedgeCfu.virV`, imported by `UpperDesign`) and takes from Paper I only `CtChartIft`, `CtChartIntegral` and `FineOrderSignedDiv`.
  It does not use Paper I's divided-difference chart (`FctCfuTheta.cfu_chart`, `FctHomotopy*`, `FctJCBound`, `FctWeighted`): no `FiveTerm` file imports them. There is one CFU stack on each side, not a shared one; unifying them would be a refactor of its own.
- TE.0' beyond `alpha = 0`: Paper I's Hankel type-(I) instance for polynomial `(P,Q)` is done (`hankelAttainment_proved`, `hbMultilevelLower_proved`); Paper II did the Airy type-(II)
  constant-Clark-pair instance in `ConcreteBootstrap/QuantC1Clark.lean` and does not edit `QuantC1Airy.lean`, which Paper I's
  `HankelQuantC1` imports.

## 7. Coverage by group

One line per group; labels by state are in Appendix A, declarations in `THEOREM_MAP.md`. Files are in
`CFT/modular_bootstrap/paper/`. Rows list only what a Lean citation must not overlook.

### 7.1 Crossing and the lower side
- **CR** (`crossing_sum_rule`; 3 done): `Crossing/`; cite the `_unconditional` forms (`SumRule.lean` originals take the proved
  `MehlerOddMomentInput`). `fw:crossing` allows half-integer `w` since PR 296 (`2w` in `Z`); that case is not in Lean and no
  headline uses it.
- **LB1** (`vlo:Bessel`, `vlo:Gap`, `vlo:PJ` done; `vlo:BesselConst` partial): existential Bessel constants; Lemma G and PJ at every
  `(w,Q)`.
- **LB2** (19 `vlo:*` labels, done): Virasoro and every `(w,Q)` (`FixedWeightBand/`); Proposition L (`vlo:L`) has no standalone
  statement (absorbed in `LemmaQData.bvChoice`, `Contour/VirasoroScaleChoice`).
- **LB3** (`ft:PP`, `vlo:J` done; `wone:ftlfw`, `wone:genlower` partial): integer `w`; `vlo:J` zero slack only;
  `wone:ftlfw` at every strict HB level for `FixedWeightProblem` (`ftlfw_hb`, zero vacuum slack) and `CommonSource` (`ftlfw_hb_commonSource`, `ftlfw_hb_commonSource_slack`), and `ft_commonSource_twoEdge` (one level, `(P,Q) = (1,0)`, zero vacuum slack, any `CommonSource`); real `w` and the slack form at fixed weight stay open; `wone:genlower` parts (1),
  (2) (zero slack, `genlower_two_src` for sources).

### 7.2 Blow-up, rigidity, weight axioms
- **BL** (`bl:T`, `bl:T1`, `bl:T2`, `bl:T4`, `bl:T5` done; `bl:norm` partial): tests with `g_vac >= 0`; `bl:norm` in the Langer
  `u`-variable and the paper's `s`-variable (`NormLimitSVariable`), with prescribed-node data as hypotheses (SLK rest); part (b) quantitatively at `m_0 = 1`, `N = Ai`, at `(H_w)` (`Rigidity/QuantChartTransfer.airy_blnorm_s_quant`) and for every `CommonSource` (`QuantChartTransferSrc.airy_blnorm_s_quant_src`, `airy_blnorm_s_quant_of_common`): `L^1`, vacuum-integral and compact `C^k` rates; the general `(P,Q)`, `m_0 >= 2` and the double-node forms are not formalised. Lemma B(c) is `lemma_T3_unconditional`.
- **RG** (`rig:R` done): every `(w,Q)`; `Att` a hypothesis as in the paper; the qualitative (R1)-(R3) are `concrete_blowup_theorem_R{1,2,3}_general`, and the quantitative Theorem R (`O(E^{1/6})` in (R1) and (R2), `O_n(E^{1/12})` and, for double zeros, `O_n(E^{1/6})` in (R3), with `E = c'^{-1/3} log c' + |s_1(c') - s_1^*|`) is `Rigidity/QuantRigidityRates.rig_R_rates` at `(H_w)`, `QuantRigidityRatesSrc.rig_R_rates_src` for every `CommonSource`, `rig_R_rates_dominated` for uniformly dominated sources (`CommonSource.ofCriterion`) and `QuantRigidityRatesMixture.rig_R_rates_mixture` for positive finite mixtures in the original parameter `c = n`; `Att` gives `s_1 -> s_1^*` without Proposition T (`tendsto_tipS1_of_att`); the abstract zero-location step is `Rigidity/ZeroLocationRate.rate_R3_of_order`.
- **W** (`n1:L4`, `n1:L2`, `n1:T3`, `n1:T5` done; `n1:P1` not planned): `n1SuperVirasoroProblem` (weight one). `n1:L2`:
  instance of L4, the comparison `v_2 = 2 pi^4` not stated. `n1:T5` is assembled in `Summary/N1FixedWeightSummary` (the structure
  `N1T5 prob`, fields `type_of%` of the proved declarations, `n1_T5 prob : N1T5 prob`, no hypothesis, every
  `FixedWeightProblem`) and completed in `Summary/N1FixedWeightSummaryFull` (`N1T5Full prob`: `N1T5` and `GtHb1`, `n1_T5_full`, `n1_T3_full`). Item (1): `thm:fixed-weight-expansion` (`ctu_main_gw_uncond`, unconditional, both sides), `fw:FWC`, `int:main` (`int_main_gap`,
  `int_main_five_term`), `int:obstr`(a). Item (2): `ds:E`, `ds:primal`, `ds:LP`, `gt:hb` ((2) `gt_hb_levels_fixedWeight`, (1) `gt_hb_1_fixedWeight`), `gt:2.1`, `gt:2.4` (`gt_2_4_a_fixedWeight`, `gt_2_4_b_fixedWeight`), the Clark
  boundary, `se:3.2`, and the lower bound. `n1:T3` is `n1_T3_full = n1_T5_full n1SuperVirasoroProblem`. Counted done at the scope of the theorem, `(H_w)`: the `int:obstr` cited in item (1)
  is its part (a) (part (b) is the spin-cone statement, not a clause here); the `gt:hb` of item (2) is `gt:hb` at `(H_w)`; of `rig:R` it needs the qualitative (R1)-(R3), of `sr:single-level`
  the cluster structure and the first-atom asymptotics. The proposed TeX wording that makes these citations exact is in the PR report (it is not applied).

### 7.3 Upper side
- **ESD** (6 done), **CMB** (14 done; `rem:cardy` is the `remarkx` Lemma A_V; `rem:P1.1` closed form `C_* = 4 pi sqrt kappa`,
  decimal numerical), **UTW** (10 done; FW-M at every weight by radial Fourier inversion on `R^{2w}`).
- **UTP** (`ut:II`, `ut:R`, `ut:T`, `ut:IIF`, `ut:I`, `ut:III`, `ut:Vac` done): `f = 1` designs at every weight, `(f,r) = (2,1)` at every
  weight (`twoZeroBump_regionII`, `twoZeroBump_pos_g`, `twoZeroBump_vacuum_core`), and general `(f, r)` with `r + 2 <= 2 f`
  (`Upper/FiniteReal`: `lemma_IIF`, `proposition_I`, `proposition_III`, `lemma_T_FR`, `proposition_V`, `window_limit_FR`; `c`-dependent
  data `D c -> d_0` through `proposition_V_diag`). `Upper/Ramped` (the `O(1)` route U*) is not a paper result.
- **T2** (`ut:T2`, `wone:clark`, `ut:ideal` done): `ut:ideal` at every `m >= 1` (`Upper/FiniteReal/IdealApproxM`, `IdealWindows`: `lemma_ideal_a`, `lemma_ideal_b`; `twoZeroIdealApprox` at `m = 2`).
- **SR** (`sr:cor` done; `sr:P`, `sr:Sigma0`, `sr:Sigma` partial; `sr:single-level` done: the position rate of (a), `u(t_k^*) = a_k + O(c^{-1/18}(log c)^{1/6})` (`k = 1`: `c^{-1/3}`), is `Rigidity/QuantRigidityRates.sr_single_level_position_rate` at `(H_w)`, `QuantRigidityRatesSrc.sr_single_level_position_rate_{src,dominated}` and `QuantRigidityRatesMixture.sr_single_level_position_rate_mixture` (original coordinate `uAiry (c n)`; its analytic-order clause is in the rebased Langer chart `c - 12 r_min`): `CommonSource` and positive mixtures, `b`-explicit (`Mixtures/SingleLevel{Src,Mixture}`), and `b = c_0^*` at `(H_w)` (`FiveTerm/SingleLevelC0Star`)): `sr:Sigma`: the vague limit and `sr:cor` hold for every crossing sequence with `Gap` at every weight (`Mixtures/SigmaGapFixedWeight`); the design-escape clause and the ultrafilter components only for extremal measures (`sigma_unconditional_probW`), far-first-site family; `sr:cor`: crossing forms take
  `SigmaConclusion` (discharged by `sigma_unconditional_probW`). In Lean: masses `1 + o(1)` for the paper's `1 + O(r) + o(1)`, closed and open
  windows (`cluster_mass_tendsto`, `cluster_mass_tendsto_open`); positions with the linear rate
  (`cluster_position`, `cluster_position_linear`, `cStar_mul_abs_airyNode`); heavy atoms (`heavy_atom_near_node`); the barycentre assertion
  (`ClusterBarycentre.crossing_barycentre_diff_tendsto`); the single-level ratios `R_n` for every cluster a single level
  (`SpectrumCorollaryRefine.single_level_ratio`, hypotheses: the window minus one point is `nu_j`-null); and `sr:eD1`
  (`SpectrumDegeneracy.log_degeneracy_asymp`, `log_degeneracy_first_o`, every cluster `i`, `K` depending only on the problem and `i`,
  from the uniform Cardy ratio `cardyV_lobe_ratio_bounds` = Lemma 4(f)). Also done: `R_n -> 1` (`Special.airyZero_ratio_tendsto`, `Upper.Rigidity.node_ratio_tendsto`; from `airyAi_neg_asymptotic`,
  `airyAi'_neg_asymptotic` at the zeros, giving `pi Ai'(a_n)^2/sqrt|a_n| -> 1`, and `airyZero_gap_tendsto`, `airyZero_abs_div_tendsto`, giving
  `sqrt|a_{n+1}| (a_n - a_{n+2}) -> 2 pi`) and the decimal `c_* = 0.118326` (`SpectrumDecimals.cStar_decimal`, `0.1183255 < c_* < 0.1183265`).
  The other quoted decimals (`0.20705` and `R_n = 0.9744, 0.9900, 0.9947, 0.9967`, all correct to the digits quoted) are script-checked
  numerics (`verify_spectral_weights.py`), outside the Lean count by owner decision (2026-12-07); so `sr:cor` is done.
  *Counting rule (owner decision 2026-12-07).* An external numerical certificate (an interval or exact-rational check run by a
  QIprojects script) may stay an explicit, documented hypothesis of the Lean statement, and a published theorem may likewise be
  taken as a hypothesis; a label whose statement is otherwise fully proved counts as done. The hypothesis is an explicit argument
  (a `Prop` structure such as `SpinZEnclosures`), never an axiom, and the headline names the scripts. Unpublished results of the
  paper itself (for example `rig:R`) are not covered by the rule.
- **UP** (no paper label; `pmix:ramped` at one component): done at every weight.

### 7.4 Two-level curve and soft-edge stability
- **TL** (`gt:2.1`, `gt:2.4` (aliases `gt:2.5`, `gt:2.6`), `se:3.2`, `se:3.1`, `se:cdual`, `se:terminal-stability` done; `gt:hb`, `se:3.3` partial): `gt:2.4`-`gt:2.6` complete at every `FixedWeightProblem` (`TwoLevel/CorollaryTwoFourComplete`: clauses (a) and (b), the `tau_j` upper and lower halves, near-optimal and extremal forms), for `CommonSource` (`Mixtures/SourceClarkComplete`) and for positive finite mixtures (`Mixtures/MixtureClarkComplete`, where `gt_2_4_b_mixture` takes the TeX's `tau_j` lower half as hypothesis and `gt_2_4_b_nearOptimal_mixture`, `gt_2_4_b_extremal_mixture` derive it); the Clark portmanteau and the clustering statements are in `TwoLevel/ClarkClustering`; `gt:hb` for `CommonSource` and `FixedWeightProblem` at every strict HB level (HB1: `gt_hb_levels`; part (1) at every `FixedWeightProblem`: `Summary/GtHbOneFixedWeight.gt_hb_1_fixedWeight`; open: mixtures in the original parameter for the LP/attainment clauses, non-atomic `lambda`, and the quantitative rates of `rig:R` and the position rate of `sr:single-level` (a), which `gt:hb` cites but does not state);
  `se:cdual` done (`se_cdual_fixedWeight`, `_fixedWeight_singleton`, `_floor`, `_common`, `_mixture` in `TwoLevel/ConstrainedDualitySE.lean`: unconditional at every fixed charge in range); `se:3.3` zero and compact offsets (`se_crossing_corollary_offset`) for the two-zero designs; `se:3.1` done (`clark_stability`, `tendsto_clarkKappa2_atTop`);
  `se:terminal-stability` done, all clauses, for fixed strict HB data (`se_terminal_stability_boundary` in `Stability/HbBoundaryCoord`: expansion `se:multilevel-slope` `hbMultiI_expansion`, `b_m > 0`, `I_N > 0` and `se:terminal-slope` (`hb_stability`), boundary chart `Z_m` with signs, `se:hb-boundary-diff`); `se:common-shift` is `hbCommonShift_lt_one`. `theorem_SE7`,
  `theorem_SE7_uniform` are the Virasoro `O(log c')` forms.
- **STAB** (`rem:thmL`, `rem:thmBstab`, `rem:corL` done; `rem:thmOloc` planned): `rem:thmBstab` for any entire `L^1`
  `AiryG` of the stated growth, non-vanishing as `exists x, f x != 0`; `rem:corL` = `FiveTerm.corL_virasoro_complete` (`FiveTerm/LowerCorLComplete.lean`, with `ConcreteBootstrap/QuantC1AiryLimit.teb_quant_c1_typeII_c1`): (a) envelope, (b) the exact slope constant `Ai'(a1)^2/(8 L_*)`, (c) `C^1` bound on `[a1 - 1, a1 + 1]` and uniform `C^1` convergence of `Psi~` to `f_*/(2 L_*)` there, (d) `x~ <= C_minus c'^{-1/3} log c'` (`corL_virasoro` has the log-free form). The TeX now names the derivative bound `C_2` (Lean: `C_1`); the thresholds `c_1`, `c_eps` are classical (normal families, `Blowup.airy_norm_limit`), not effective.

### 7.5 Duality, attainment, infinite-order limit
- **DU** (`ds:D1`, `ds:M`, `ds:E`, `ds:E1`, `ds:farkas` done): `ds:farkas` is `FarkasGeneral.ds_farkas_general` (existence and Carathéodory clauses for every locally
  compact Hausdorff `Y`, `C_0 >= 0`; index type `I : Type`; compactness, subsequence and symmetry clauses under a metrizable one-point
  compactification of `Y`, `FarkasSubseq.ds_farkas`, as in the paper). `ds:E1`:
  `Duality/CorollaryE1Atomic.ds_E1` (fixed `(w,Q)`: gap and atomicity in one statement), `Mixtures/CorollaryE1` (`ds_E1_mixture` for
  positive finite mixtures; `ds_E1_rigidity_common`, `ds_E1_rigidity_mixture`: the `(Gap)` consequence for `sr:Sigma0`, `sr:Sigma`).
- **PA** (`ds:primal` done; `dsl:one-level-clusters`, `dsl:near-opt-mass` partial; `dsl:hb-clusters`,
  `dsl:hb-mass` partial (sources and fixed weight, every strict level; raw shrinking/near-window clauses and the `exp(-gamma n^{1/3})` corollary done (`Mixtures/HBRawMassNearExp`; the `_nonS` double-node form of the corollary not stated)); `dsl:compact-mass` recalled): section 5.1. `dsl:strip-fixed` done (moved from partial) at every fixed charge `12 S <= c~`: `FixedWeight.dsl_strip_fixed` ((a) with evenness of `G` and
  the real-analytic extension of `g` to `(-c~/12, inf)` (`StripAnalytic`); (b) `0 < T_weak <= T_V < inf`, `0 < T_V <= T_F < inf` (`StripFixedThresholds`))
  and `Mixtures.dsl_strip_fixed_common` for common sources and rebased mixtures (signed Borel `lambda`). `dsl:one-level-clusters` (a), (b) (`one_level_clusters`) and `dsl:near-opt-mass`/`dsl:D1-exact`/`dsl:d1-asym`
  (`one_level_near_opt_mass`) for `(H_w)` `FixedWeightProblem` only; `b_n = T_V - T_*` is identified with `c_0^*(w,Q)` in `FiveTerm/SingleLevelC0Star`.
- **LP** (`ds:cay`, `ds:cont`, `ds:mom`, `dsl:poly-compact`, `dsl:positive-ray`, `ds:LP` done; `dsl:reserve` partial): `ds:cont`
  for real-analytic `v` (stronger than the paper); `ds:mom`, `dsl:poly-compact` for arbitrary real odd targets
  `|b_k| <= (C_2 k)^k` (`ds_mom_ref`, `poly_compact_ref` the positive-reference corollaries); `ds:LP` (i)-(iii) and the compact-`F` clause in `(H_{w,lambda})` (`ds_LP_i_dom`, `ds_LP_ii_dom`, `ds_LP_iii_dom`, `ds_LP_compact_dom` for a `DominatedSource`; the `(H_w)` corollaries `ds_LP_i_of_dom`, `ds_LP_ii_of_dom`, `ds_LP_iii_of_dom`, `ds_LP_compact_of_dom` through `ofFixedWeight`); `dsl:reserve`
  as `dslReserve` (general `d` not formalised).

### 7.6 Five-term expansion
- **FIVE0** (`cts:langer`, `cts:phaselock`, `cts:main`, `ctu:jets`, `cts:involution`, `ctu:common-functional`, `ctu:piece4` done;
  `cts:base-jets` planned): the Virasoro data (weight one, `A = 1`) for `cts:*`; `ctu:common-functional` and `ctu:jets` at general `(w,A)` through `Mixtures/Jets*` and `PmixJets` (PM-0b): `JetAmplitude` carries the amplitude conditions; `ctu:jets` (b) `g1OutWA_eq`, `g3OutWA_eq` for all `w >= 1`, product additivity `I1Amp_mul`, `I3Amp_mul`, `goutWA_factor`, `c0Star_WA_succ`; (c) pointwise form `goutWA_sigma_formula`; (a) `GA4_eq_exp_lfPoisson` (`G_{A,4} = exp L_f(P(z))`), `lfPoisson_jet`, `exists_lfPoisson_extension` (complex `O(z^4)` expansion, `Mixtures/JetsComplexTaylor`), `GA4_*`; `ctu:jets` as a whole is `CtuJetsFull.ctu_jets` (adds the arc modulus `goutWA_edge_modulus`, `exists_log_GoutWA_taylor`, product additivity over a `FixedWeightProblem`, the `sigma`-quotient and the detuning ratio) and (a) alone `CtuJetsStatement.ctu_jets_a`; `ctu:piece4`: `CtuPiece4Statement.ctu_piece4` (general `mu > 0`: `G_mu = GA4 (Aexp mu)` bounded, zero-free, with moduli, `L = tau1 z - 8 ell_mu(0) z^2 + tau3 z^3 + O(z^4)`, `ell_mu(0) = sqrt2 mu/(e^{4 mu arsinh 1} - 1)`, and the eight values `tau1_half` ... `tau3_three`); `ctu:common-functional` defect, minimum and equality (`comb_*_WA`) match, and clause (3) is `CtuCommonRegularisation.ctu_common_regularisation` (`comb_regularisation_WA`, `fEps_smooth_at_one`, `detEps_sub_one_bounds`, `1 + sqrt2 < cosh(pi/2)`); the class statement of (1) (admissible `H = G F` one class for all `(w, A)`) and the whole lemma are `JetsEndpointI.ctu_common_functional` (with the paper's two-sided `|1+z^2|^{-1}(log)^{w-1/2}` bound `goutWA_near_I_two_sided`, `HConj`, `ctu_common_class_iff`; the "`= c_0^*` for products" is the definition `c0StarOf`). `cts:involution` is `CtsInvolutionStatement.cts_involution` (preface, (1) with the two-sided endpoint bounds `gout_near_I_two_sided` near `+-i` (`OuterEndpointI`; also `gout_near_one_log_O1`) and `gout_unique` (`VirasoroUnique`), (2) `gout_sigma_formula`, (3) `gout_coupling`), and clause (2) in the paper's `b`-form is `CtsInvolutionB.cts_involution_paper` (`w(z) = sqrt2 (1-z^2)/(1+z^2)`, `b^2 = bSq = pi^-2 bSqW (w)` with `bSqW w = 2(w-1) S((w-1)/2)^2` the single-valued `(arccosh w)^2`, `-b(sigma z)^2 = qHat(z)^2 b(z)^2`, simple zero at `z_0`, the fourth root `Q = qHat^{1/2}` by continuity and positivity on `(0,1)`). `OuterDatum` (used by `cts:main`) keeps only the weaker bound `c <= |G| <= C|1+z^2|^{-5/4}` (`gout_near_I`); `gout_near_one` is the two-sided `|z-1|^{1/2}` bound. Lean's
  jet route (strip coordinate, Poisson slope of `hbarA`, strip-Cauchy identities) does not follow the paper's four-piece
  integration by parts in `y`; both give `g1 = 3 + 6/pi - 16 sqrt2 xi_*` and `g3 = 7 - 18/pi - (16 sqrt2/3) xi_*` (about
  `-0.8459`; the paper's `-0.84562`), `gamma0 = (21 pi - 78 + 8 sqrt2 pi xi_*)/40`.
- **FIVEL** (`ctl:pass2`, `ctl:freeze` done; `cts:edge-hankel`, `cts:rosc-uncond`, `cts:boas`, `cts:cauchy-dual` partial;
  `ctl:dyadic` planned): section 2.1. `cts:lower-main` (Lean `c` = paper `c'`) is unconditional at Virasoro
  (`spinless_lower_of_inputs`; its `c`-centred second display is `spinless_expansion_physical`).
- **FIVEU** (`pm:tip-match`, `cts:tip-shared` done; `cts:smooth-env`, `cts:transfer`, `cts:upper-design`, `cts:regionII-floor`, `cts:shifted-langer`, `cts:upper-vac` partial: Virasoro, unconditional, scopes in the counting rule (Counts)): section 2.2.
- **FIVEW** (`ctu:main` (`ctu_main_gw_uncond`), `ctu:O1` (`ctu_O1_gw`), `thm:fixed-weight-expansion` done at every `FixedWeightProblem`; `ctu:table` done (closed forms in `CtuTable` and the `c`-centred columns in `CtuTableCentred`; the quadrature decimals are numerical evidence, outside the Lean count); `ctu:strip` done (`CtuStripStatement.ctu_strip`: (1) and (2) with one threshold); `ctu:weight` done (`CtuWeightStatement.ctu_weight`: finite signed measure `mu_p - mu_n` on `[0, R]`, error `C/(c^2 x^2)` on `x >= x_0`, locally holomorphic clause on compact `K` in `{Re b > 0}`, relative form, product-amplitude clauses; per-shift steps `CtuWeightShift`, `CtuWeightComplexShift`; measure level `CtuWeightMeasure`, `CtuWeightComplexMeasure`); `ctu:tip-window` done (`CtuTipWindowStatement.ctu_tip_window`, all clauses of (1)-(4)); `ctu:tip-kernel` done (`CtuTipKernelStatement.ctu_tip_kernel`: clauses (1), (2) with the linear moment at both cuts `K = 2 N_split` and `K_1 = ⌊N_split/2⌋`, and the `t`-chart finite part (3) with error `O(c^{-4/3} log c)`, `CtuT3Final.t_chart_finite_part`)): section 2.1.

### 7.7 Positive mixtures
- **PM** (eight labels partial, four planned; `pmix:floor-criterion`, `pmix:jets` and `pmix:weight` done). Scopes: `pmix:weight`
  ((a) and (b) at general signed `lambda`: `pmix_weight_a_dom`, `pmix_weight_b_dom`; (c) for the test classes, `pmix_weight_c_testClass_dom`, and the (W1)-(W4) half for every `CommonSource`, `Mixtures/WeightAxioms`: done); `pmix:crossing` ((b) at general signed `lambda`: `pmix_crossing_b_dom`, `k7_dom`, `comb_term_le_dom` in `Mixtures/DominatedCrossingB`, with `|h_0(-alpha)| <= 2` a hypothesis; (b) is stated once for a measure source, `pmix_crossing_b_meas`, `comb_term_le`; the discrete `AdmissibleSpectrum` wrapper of (a) is not ported); `pmix:floor-criterion` (done: `pmix_floor_equiv_dom` for general finite signed `lambda`, the full (1) <=> (2) <=> (3), and `pmix_floor_fixed_charge_iff_dom` for one charge); `pmix:jets` (done: `pmix_jets_dom` needs only the floor at one charge, `pmix_jets_strict_concave_dom`; atomic forms `pmix_jets_common_full`, `pmix_jets_signedMeasure` (`Mixtures/PmixJetsFull`); strict concavity `jMinWA_strictConcaveOn`, Hessian `jSeg_hasDerivAt_second`; `pmix:jensen`: `MixtureData.pmix_jensen_full`, unconditional); `pmix:punif` (no separate `-5/2` bound on `G`); `pmix:ramped` (at
  `d = M0 c'^{-1/3}` for each fixed `M0`); `pmix:smooth` (coefficient `1/2` for `3/8`, hypothesis (i) on the whole window, vacuum
  step at `d = M0 c'^{-1/3}`); `pmix:o1` (two-sided for every `CommonSource`, `pmix_o1_lower_common`, `pmix_o1_common`, `pmix_o1_levels_common`; the comparison clause `T_mix >= min_i T_{V,i}(n - 12 r_i)` is `pmix_o1_component_comparison_unconditional` (`0 < c`, `12 Smax <= c`; `pmix_o1_component_strict_gt` is a Lean addition); `pmix:liminf` done: `pmix_liminf_unconditional` / `pmix_main_1_liminf` (`pmix_liminf_of_component_c0` is its conditional form; the component bounds are `generalWeight_T_weak_c0_lower`); since PR 304 a
  strictness clause, not in Lean); `pmix:vac` (`(1,0)`, `(2,1)`, any common source; second limit one-sided; `g > 0` proved where
  the interface asks `0 <= g`; Lean absorbs the paper's `sqrt(n') lambda^gamma = o(1)` transform step into the window comparison;
  at `f = 1` the lobe is controlled by sign, not the paper's absolute tail bound). Optional: generalise W-P5 in place to sources
  (`VacWindow/VacCore/VacProp` become wrappers); re-derive `Crossing/SumRule` from the ported forms (needs
  `crossingBounds_ofProblem`); general Borel `lambda`.
  `pmix:duality` (`pmix_duality_common`, `pmix_duality_mixture`: `dsl:strip-fixed`, `ds:E`, `ds:primal`,
  `ds:LP` for every `12 S' <= c~`, no strip hypothesis; analyticity clause as for `ds:primal`). `pmix:rigidity` partial: (a)
  `Sigma_0`/`Sigma` and first-node mass for `CommonSource` (`src_sigma_unconditional`, `src_first_node_mass_of_gap`); (b) exclusion at
  zero offset (`src_two_level_exclusion`), vague convergence (`src_theorem_two_six`), atom weight (`src_tendsto_atom_weight`),
  constrained attainment (`src_two_level_constrained_attainment`). `D_2` lower bound: `genlower_two_src` (`SourceClarkUniform`, `CommonSource`). The mixture forms (rebase transport, positive-mass existence for `A_2 < A_2^*`, offset `R_off`, `pmix:D1` log asymptotic for fixed `r`, original `n`) are in `Mixtures/MixtureClarkAssembly`, `MixtureClarkComplete`, `MixtureOneLevelComplete`, `MixtureD1` and assembled in `pmix_main_complete`; not formalised: the `o(n^{1/3})` shrinking-window refinement of `pmix:D1`; (c) is PM-3 (PM-3A, PM-3R), done for `CommonSource` (`src_hb_threshold`, `src_hb_vagueLimit`) with the thresholds and occupancy also for finite mixtures (`mix_hb_threshold`, `mix_hb_occupancy`).

### 7.8 Integrality
- **INT** (`int:int-closed`, `int:shell-inv`, `int:cheb`, `int:cheb-explicit`, `int:repair-identity` done; `int:reserve` and `int:atom` done; `int:obstr`, `int:repair`,
  `int:sonine`, `int:hb-reserve`, `int:strict-weak` done; `int:main` done (gap bound at `(H_w)`, every `CommonSource`, dominated source and positive finite mixture, five-term corollary, Airy rigidity and cluster clauses of the integer optimisers: `int_main_gap`, `int_main_gap_{src,dominated,mixture}`, `int_main_clusters_{src,mixture}`, `int_main_rigidity_{src,mixture}`); `int:hb-integer` done: for `CommonSource` (gap, attainment, site positivity, cluster-mass and concentration clauses: `int_hb_integer_gap`, `int_hb_integer_optimiser`, `int_hb_integer_clusters_src`; also for positive finite mixtures in the original parameter: `int_hb_integer_{gap,optimiser,clusters}_mixture`; signed Borel `lambda` included)). `int:int-closed` for proper metric spaces (the paper's closed `Y ⊆ R^d` is a special case); `int:shell-inv` with the
  cell step a hypothesis (as in the paper's use), Lean stage `j` = paper `k-1`, `nu_Z` a `Measure.sum` (merging coincident atoms
  not formalised); `int:repair-identity` with the existence of `f` from `||P U P|| < 1` a hypothesis; `int:repair` and `int:sonine`: proved at integer weights `w >= 1` only (paper: real `w >= 1`, real `w >= 1/2`), parts (1)-(3) of `int:repair` by `hankel_repair` with constant `sonineRepairConst` (Weber's integral `weber_laplace`, radial Fourier concentration `fourier_concentration_radial`, `hankelSonine_inv` with bound `max 4 (2048 pi^2 B^2 e^{16 pi B})` in place of the paper's constants; the Taylor core is `hankelDual_bound`, `int:Hw-eta` in the `1/m!` form) in `Integrality/{WeberLaplace,SlitMaxMod,FourierConcentration,RadialConcentration,HankelFourier,HankelSonine,RepairHankel}.lean`; `int:atom` done (abstract floor `W`, as in the paper) in `Integrality/{AtomBounds,AtomCell,Atom}.lean` (`int_atom_common`, `int_atom_cheb_explicit`, `int_atom_fixedWeight`); `int:obstr`(a) done at `(H_w)` (`int_obstr_a`,
  `int_obstr_a_primal` in `Integrality/IntegerObstruction.lean`, every fixed charge `12 S <= c~`) and for `FloorData`/`CommonSource` sources and finite mixtures (`Integrality/IntegerObstructionSrc.lean`),
  and (b) is partial (INTS). INT-2 at `(H_w)`, `m_0 = 1` (`Integrality/Reserve{Core,Measure,Sharp,SharpHelpers}`): `int_reserve_lower_testClass` (uniform for
  `0 < eta <= H c`, `H = o(c^{1/3})`, no lower restriction on `eta`; terminal-atom argument), `int_reserve_lower_const`, `int_reserve_measure`,
  `int_reserve_measure_const` (`int:reserve`, `int:res-bound`, `int:res-meas`: done at `(H_w)`); `int_reserve_sharp`, `int_reserve_upper_witness`
  (`int:reserve-var`: done); `int:hb-reserve` done: (a)-(c) at every strict HB level for `CommonSource` and finite mixtures (INT-2HB: `int_hb_reserve_*`, signed Borel `lambda` included); `int:strict-weak` done (`int_strict_weak` at `(H_w)`; `src_T_weak_eq_T_V` for `CommonSource`; `mixture_T_weak_eq_T_V`). Axioms `[propext, Classical.choice, Quot.sound]`;
  `lake build FormalResearch.ModularBootstrap FormalResearch.SignUncertainty` 22,105 jobs.
- **INTL** (5 not planned). **INTS** (`int:axis-trace`, `int:cheb2d-explicit` done; `int:cos2d-repair` partial; `int:cheb2d` planned, `int:cont-spin` done; see 7.9).

### 7.9 Spin
- **SPINF** (`spinnotes:S21`, `S22`, `S22b`, `S23`, `S24`, `S3`, `scal:C1`, `scal:C3` done; `spinnotes:S1` done to stated skeleton scope with `spinS1a`, `spinS1b`, `spinS1c`, `spinS1d`, `spinS1e`, partial relative to the `T`-invariance remark of S1(a)).
- **SPIND** (eight `sd:*` done (`sd:R` through `Spin/SpinDRPaper.sd_R_paper`); `sd:spinmoment` partial (SD-AG second moment, SPIN-M)).
- **SPIN4** (all fourteen `s4:*` done; `s4:5.2` is `spinS4_5_2_general` (asymmetric interval, closed chart endpoints allowed; `Spin/SpinS4_5_2General`), `spinS4_5_2_diameter` and `spinS4_5_2_closedChart` (the full real Langer diameter `|u| <= L n^{2/3}`, `L <= AC(1)^2`, `Spin/SpinS4_5_2Diameter`), and `spinS4_5_2_window` (the good-circle window sentence, `Spin/SpinS4_5_2Window`): `spinS4_2_1`-`spinS4_6_1`, `spinS4_4_4`, `spinS4` in `Spin/SpinS4*.lean`; the statements of `s4:2.3`, `s4:5.2` and the truncated inverse were corrected to match `spinning_s4.tex`). **SPINZ** (Part L complete: all labels, including `spinnotes:L3a`, `L8`, `L8a`, proved from `SpinZEnclosures` and `SpinZAuxEnclosure`; `Spin/SPINZ_PARTL_PLAN.md`).

- **INTS** (`Spin/{SpinAxisTrace,SpinCheb2D,SpinCos2DOp,SpinCos2DRepair,SpinIntObstruction}.lean`): `spin_axis_trace` (`int:axis-trace`, slightly stronger), `cheb2d_explicit` (`int:cheb2d-explicit`) done; `cos2DOp_inv` ((int:AR2d-inv)) and `cos2d_repair` (`int:cos2d-repair`) partial: existence of a crossing-exact continuous exterior density with the (int:r2d-bound) estimate, `sigma(R^2) + mu(R^2)` for `||eta||_TV`, operator form `D^{2D}[eta]` not stated; `int_obstr_b`, `int_obstr_b_sym` (`int:obstr`(b) partial: `Delta_best^R` taken as `a + T^B`, a certified threshold; identification with the real optimum via `spinDSD` not part of the theorem). Not formalised: `int:cheb2d`. `int:cont-spin` is done (INT-7, `Spin/SpinContMain`, `Spin/SpinContSwap`).

### 7.10 Results recalled from Paper I (`recalled_paper1.tex`)

Stated in Paper II without proof; they belong to Paper I's plan and Lean, except four whose Lean is in this lane's directories
(`gt:1.0`, `teb:quant_c1`, `teb:kernel`, `teb:mellin`).

| label | result | Lean | status |
|---|---|---|---|
| `ap:thmD` | Theorem D (Airy defect) | `airy_defect_ball`, `airy_defect_bound`, `airyNC_defect_bound` (`Special/AiryCft*`) | formalised |
| `ap:corD1` | Corollary D1 (`nu < -1`) | `airy_quadrature` | formalised |
| `ap:lemH`, `ap:lemHp` | Lemmas H, H' | none (route avoided: `airyQ_sampling` via Fejér-Riesz, `Complex/Hardy*`) | not formalised, not used |
| `ap:lemFR` | Lemma FR | none as stated; Paper II uses `airy_defect_ball_split`, `clark_defect_ball_split_uniform`, `quad_arc_boundClark_uniform` | not formalised as stated |
| `lam:Q2` | Lemma Q2 (orthonormal signed cardinal basis of `PW`) | `airyPW_hilbertBasis` (`Special/AiryTransformHilbert`), `airyPW_eval_inner` (`Special/AiryTransformRKHS`) | formalised (basis, reproducing kernel) |
| `thm:airy-product` | Airy product space (real `G` = finite real span of `PW` products) | none; PM-3A avoids it (Paper I AS3-AS5) | not formalised; used only in the TeX proof of PM.12(c) |
| `ap:thmQ` | Theorem Q | `airyQ_hasSum_unc`, `airyQ_sampling`, `airyQ_pointwise_sharp`, `airyNC_hasSum_unc` | formalised (1)-(4) |
| `lam:thmB` | Theorem B | `airy_sign_uncertainty`, `airy_sign_equality_iff` | formalised |
| `gt:1.0` | Lemma 1.0 | `clark_good_circle_at`, `clark_good_circle_uniform` (`ConcreteBootstrap/ClarkDiscBoundsUniform`) | formalised |
| `gt:1.0p` | Lemma 1.0' | `airyPQ_good_circle` | formalised |
| `gt:1.0pp` | Lemma 1.0'' | `airyPQ_hasSum_unc`, `airyPQ_lemma44_hasSum` | formalised for `Q != 0` |
| `gt:1.1` | Theorem 1.1 | `airyClark_quadrature`, `airyClark_hasSum_unc` | formalised |
| `lem:hb-uniqueness` | Lemma H.2a | `hb_uniqueness` | formalised |
| `gt:1.2` | Theorem 1.2 | `clark_two_node_uncertainty`, `clark_two_node_equality_iff` | formalised |
| `sr:window-pairing`, `sr:WR` | Lemmas WP, WR | `lemma_WP`, `lemma_WR`, `ft_WR_hb` (`FoldTip/WindowPairing`, `DualMeasures`), `ft_WR_general` (`FoldTip/WeightRecoveryGeneral`) | formalised (WR for any real entire `N` and at the HB levels, no integrability hypothesis on the tests; the `R = 1` test is the extended-real `h_one`); not in Paper I's plan |
| `teb:quant_c1` | Proposition TE.0 | `teb_quant_c1_typeII` (`ConcreteBootstrap/QuantC1Airy`) | partial: formalised at the Airy type II instance (constant caveat in 5.1); the general form over a `BootstrapInstance` is partial (SignUncertainty PLAN) |
| `teb:quant_c1_near` | Remark TE.0 flat | none | FIVE-W; not needed at Virasoro |
| `teb:quant_c1_hb` | Proposition TE.0' | `teb_quant_c1_clark_typeII`, `_firstLevel` (`m_0 = 2`) | partial: general `(P,Q)` is proved on Paper I's side (`hbMultilevelLower_proved`); the quantitative form at `(P,Q) = (1,0)`, type II, `r_inf = 0` is `teb_quant_c1_airy_rate` and `teb_quant_c1_airy_violator_and_slopes` (`Rigidity/QuantAiryProfile`, with the supporting `Rigidity/QuantAiry*` modules); other `(P,Q)` and `r_inf` not formalised |
| `teb:bootstrap` | Theorem TE.2 | `teb_bootstrap_part1/2/3`, `teb_bootstrap_hb`, `teb_mellin_o1_lower` | formalised for (1)-(5); clause (6) (near-threshold one-level tests, `|ũ_T - a_1| <= K_1 c^{-1/3}`, no violator condition; added by QIprojects PR 322 for the FIVE-W lower proof and used by `ctl:dyadic`) is not in Lean. Lean's Virasoro and general-weight lower bounds are proved without it (FIVE-L, `GeneralWeight/`) |
| `teb:kernel` | Lemma TE.1 | `stripPoisson_representation_symm` (`StripBand/StripPoissonRep`) | partial: (a) formalised for the strip instance; the Paper I kernel bounds are in `Complex/StripPoisson` (SignUncertainty PLAN) |
| `teb:edge-osc` | Lemma TE.1a | `teb_edge_osc` | formalised |
| `teb:mellin` | Proposition TE.3 | `teb_band_reduction`, `teb_band_reduction_quantified` (`StripBand/BandReduction`) | partial: part (1) (`teb_band_reduction`, strip instance); parts (2)-(3) for the Hankel instance only (SignUncertainty PLAN) |

## Appendix A. Label index

Every stated result of the paper and supplement at `80acaed64`, by file. Format: state / group: labels (aliases). D done, P partial,
PL planned, NP not planned, R recalled from Paper I. Groups are those of section 7.

**`blowup_limit.tex`** (6)
- D / BL: `bl:T`, `bl:T1`, `bl:T2`, `bl:T4`, `bl:T5`
- P / BL: `bl:norm`

**`comb_estimates.tex`** (9)
- D / CMB: `cmb:K0`, `cmb:K1`, `cmb:K2`, `cmb:K3`, `cmb:K4`, `cmb:K5`, `cmb:K6`, `cmb:K7`, `cmb:K8`

**`constant_term_lower_log.tex`** (3)
- D / FIVEL: `ctl:pass2`, `ctl:freeze`
- PL / FIVEL: `ctl:dyadic`

**`constant_term_slit_strip.tex`** (18)
- D / FIVE0: `cts:langer`, `cts:phaselock`, `cts:main`
- D / FIVE0: `cts:involution`
- PL / FIVE0: `cts:base-jets`
- P / FIVEL: `cts:edge-hankel`
- D / FIVEL: `cts:lower-main` (both displays at Virasoro; `c`-centred one in `UpperFiveTermPhysical`)
- P / FIVEL: `cts:rosc-uncond`, `cts:boas`, `cts:cauchy-dual`
- D / FIVEU: `pm:tip-match`, `cts:tip-shared`
- P / FIVEU: `cts:smooth-env`, `cts:transfer`, `cts:upper-design`, `cts:regionII-floor`, `cts:shifted-langer`, `cts:upper-vac`

**`constant_term_universality.tex`** (10)
- D / FIVEW: `ctu:main`, `ctu:O1` (`ctu:Airy`, `ctu:c0`), `ctu:strip`, `ctu:weight`, `ctu:tip-window`, `ctu:tip-kernel`, `ctu:table`
- D / FIVE0: `ctu:jets`
- D / FIVE0: `ctu:common-functional`
- D / FIVE0: `ctu:piece4`

**`crossing_sum_rule.tex`** (3)
- D / CR: `fw:abel`, `fw:crossing`, `fw:FWC`

**`dual_spectrum.tex`** (7)
- D / DU: `ds:D1`, `ds:M`, `ds:E`, `ds:E1`, `ds:farkas`
- D / PA: `ds:primal`
- D / LP: `ds:LP`

**`dual_spectrum_limit.tex`** (12)
- D / LP: `ds:cay`, `ds:cont`, `ds:mom`, `dsl:poly-compact`, `dsl:positive-ray`
- P / LP: `dsl:reserve`
- R / PA: `dsl:compact-mass` (Paper I `lem:qual-compact`, Lean `Analysis.qual_compact`; Paper II's case `compact_negative_mass`)
- D / PA: `dsl:strip-fixed`
- P / PA: `dsl:one-level-clusters`, `dsl:near-opt-mass`, `dsl:hb-clusters`, `dsl:hb-mass`

**`edge_transform_sd.tex`** (6)
- D / ESD: `esd:asym`, `esd:hankel`, `esd:global`, `esd:phase`, `esd:lemmap`, `esd:lemma`

**`integrality.tex`** (14)
- D / INT: `int:int-closed`, `int:shell-inv`, `int:cheb`, `int:cheb-explicit`, `int:repair-identity`, `int:atom`, `int:reserve`, `int:hb-reserve`, `int:strict-weak`, `int:hb-integer`, `int:main`
- P / INT: `int:repair`, `int:obstr`, `int:sonine`

**`integrality_lattice.tex`** (5)
- NP / INTL: `int:lat-reserve`, `int:poinc`, `int:amgm-floor`, `int:lat-repair`, `int:int-spin`

**`integrality_spin.tex`** (5)
- D / INTS: `int:axis-trace`, `int:cheb2d-explicit` (`int:W0-2d`), `int:cont-spin`
- P / INTS: `int:cos2d-repair`
- PL / INTS: `int:cheb2d`

**`lower_o1_two_edge.tex`** (27)
- D / LB1: `vlo:Bessel`, `vlo:Gap`, `vlo:PJ`
- P / LB1: `vlo:BesselConst`
- D / LB3: `ft:PP` (`wone:Q`), `vlo:J` (`int:Jslack`)
- D / LB2: `vlo:S1` (`wone:transfer`), `vlo:S2`, `vlo:S3`, `vlo:S4`, `vlo:S5`, `vlo:S6`, `vlo:XV`, `vlo:J40`, `vlo:J41`, `vlo:J42`,
  `vlo:YV`, `vlo:E2`, `vlo:F`, `vlo:Zp`, `vlo:J7Q`, `vlo:Dp`, `vlo:Z`, `vlo:L`, `vlo:J10escape`
- P / LB3: `wone:ftlfw`, `wone:genlower`

**`n1_super_virasoro.tex`** (5)
- NP / W: `n1:P1`
- D / W: `n1:L2`, `n1:L4` (`wone:weightlem`), `n1:T3`, `n1:T5` (`Summary/N1FixedWeightSummaryFull`)

**`positive_mixtures.tex`** (17)
- D / PM: `pmix:rebase` (`RebaseAffine`, `RebaseAnalysis`, `RebaseVague`), `pmix:duality` (`Mixtures/Duality`, `Duality/Primal/PrimalFull`), `pmix:weight` (`Mixtures/ShiftAsymptotics`, `Mixtures/WeightAxioms`, `Mixtures/DominatedWeight`)
- D / PM: `pmix:floor-criterion` (`Mixtures/DominatedFloorSufficiency`: `pmix_floor_equiv_dom`, general finite signed Borel `lambda` on `[0, S]`; `floor_criterion`, `CommonSource.ofCriterion` derived from it), `pmix:jets` (`Mixtures/DominatedJets`: `pmix_jets_dom` from the fixed-charge floor at one charge, `pmix_jets_strict_concave_dom`; atomic `pmix_jets_common_full`; `pmix:jensen`: `MixtureData.pmix_jensen_full`)
- P / PM: `pmix:crossing`, `pmix:punif`, `pmix:ramped`, `pmix:smooth`, `pmix:o1`,
  `pmix:vac` (`Mixtures/VacGeneralFR`: all `0 <= r < f` too), `pmix:rigidity` (mixtures: clause (4), `pmix_main_4_full` in `Mixtures/MixtureClarkAssembly.lean`, `Mixtures/MixtureClarkComplete.lean`), `pmix:dominated` (`Mixtures/PmixMain.lean`, `Mixtures/SourceD1.lean`, `Mixtures/PmixDominatedClauses.lean`, `Mixtures/PmixDominatedComplete.lean`, and `pmix_dominated_complete` in `Mixtures/PmixComplete.lean`; Laplace-positive signed Borel `lambda`; open only the `pmix:D1` shrinking-window remark inherited by (c))
- D / PM: `pmix:main` (complete assembly of clauses (1)–(5) in `Mixtures/PmixComplete.lean` (`pmix_main_complete`) and `Mixtures/PmixMainClauses.lean`, with base clauses in `Mixtures/PmixMain.lean` and leaf modules `Mixtures/MixtureHBLevels`, `Mixtures/MixtureDualityExact`, `Mixtures/MixtureRebaseHelpers`, `Mixtures/MixtureRigidityR`, `Mixtures/MixtureOneLevelComplete`, `Mixtures/MixtureD1`, `Mixtures/MixtureClarkAssembly`, `Mixtures/MixtureClarkComplete`, `Mixtures/MixtureHBClusters`, `Mixtures/MixtureHBMass`, `Mixtures/MixtureHBRawMass`, `Mixtures/MixtureHBRawMassGeneral`, `Integrality/IntMainSrc`; secondary rate/shrinking-window/`C_vac > 0` omissions listed in item 2), `pmix:hbphase`, `pmix:hbtap`, `pmix:hbtap-wr`

**`recalled_paper1.tex`** (24)
- R / REC: `lam:Q2`, `thm:airy-product` (added at QIprojects `b4ea36af1` for PM.12(c)), `ap:thmD` (`thm:airy-defect`), `ap:corD1`, `ap:lemH`, `ap:lemFR`, `ap:lemHp`, `ap:thmQ` (`thm:airy-quadrature`),
  `lam:thmB` (`ap:thmB`, `thm:airy-threshold`), `gt:1.0`, `gt:1.0p` (`lem:hb-good-circles`), `gt:1.0pp` (`lem:hb-quadrature`),
  `gt:1.1` (`cor:clark-quadrature`), `lem:hb-uniqueness`, `gt:1.2` (`thm:clark-threshold`), `sr:window-pairing`, `sr:WR`,
  `teb:quant_c1` (`prop:airy-local-stability`), `teb:quant_c1_near`, `teb:quant_c1_hb` (`prop:hb-local-stability`),
  `teb:bootstrap` (`thm:strip-feedback`), `teb:kernel` (`lem:strip-poisson`), `teb:edge-osc`, `teb:mellin` (`prop:mellin-feedback`)

**`remainder.tex`** (9, including the `remarkx` Lemma A_V)
- D / CMB: `rem:P1.1`, `rem:P1.2`, `rem:analytictip`, `rem:analyticII`, `rem:cardy`
- PL / STAB: `rem:thmOloc`
- D / STAB: `rem:thmL`, `rem:thmBstab`
- D / STAB: `rem:corL`

**`rigidity.tex`** (1)
- D / RG: `rig:R` (qualitative (R1)-(R3) `concrete_blowup_theorem_R{1,2,3}_general`; quantitative rates `Rigidity/QuantRigidityRates.rig_R_rates` at `(H_w)`, `rig_R_rates_src`, `rig_R_rates_dominated`, `rig_R_rates_mixture`)

**`soft_edge_two_level_stability.tex`** (5)
- D / TL: `se:3.2`, `se:3.1`, `se:cdual`, `se:terminal-stability`
- P / TL: `se:3.3`

**`spectral_rigidity.tex`** (5)
- D / SR: `sr:cor`, `sr:single-level`
- P / SR: `sr:P`, `sr:Sigma0`, `sr:Sigma`

**`spinning_calibration.tex`** (2)
- D / SPINF: `scal:C1`, `scal:C3`

**`spinning_airy_moment.tex`** (1)
- P / SPIND: `sd:spinmoment` (SD-AG; SPIN-M proves the `k = 2` case of `sd:spinmoment-moments`; the old sub-labels `-ratio`, `-endpoint`, `-pair` left the paper, their Lean theorems remain as steps)

**`spinning_dual.tex`** (8)
- D / SPIND: `sd:M`, `sd:P`, `sd:SD`, `sd:W`, `sd:V`, `sd:A`, `sd:LP`, `sd:R`

**`spinning_foundations.tex`** (7)
- D / SPINF: `spinnotes:S21`, `spinnotes:S22`, `spinnotes:S22b`, `spinnotes:S23`, `spinnotes:S24`, `spinnotes:S3`
- P / SPINF: `spinnotes:S1` ((a), (b), (c), (d), (e) all proved to stated skeleton scope; `T`-invariance remark of (a) omitted)

**`spinning_integer_exact_slope.tex`** (4)
- D / SPINZ: `spinnotes:K1` (hypothesis `K1PosHyp` = `k1_pos`; `spinZ_K1_paper`, literal `S*_slit`)
- D / SPINZ: `spinnotes:K2`, `spinnotes:K4`, `spinnotes:K4a` (certificate hypothesis `SpinZEnclosures`; `spinZ_K4a_paper`)

**`spinning_integer_liouville.tex`** (13)
- D / SPINZ: `spinnotes:L0a`, `spinnotes:L0b`, `spinnotes:L3`
- D / SPINZ: `spinnotes:L1`, `spinnotes:L2`, `spinnotes:L3a`, `spinnotes:L4`, `spinnotes:L5`, `spinnotes:L6`, `spinnotes:L7`,
  `spinnotes:L8`, `spinnotes:L8a` (certificate hypotheses `SpinZAuxEnclosure`, `SpinZEnclosures`; `spinZ_L4_paper`)
- NP / SPINZ: `spinnotes:L9` (a statement about the outcome of a verification script, not a mathematical claim; the identities it lists are proved in Lean inside the L.1-L.8 modules, and the interval enclosures stay the hypotheses of `SpinZEnclosures`)

**`spinning_integer_overview.tex`** (2)
- D / SPINZ: `isl:main` (`isl_main_paper`, certificate hypotheses `SpinZAuxEnclosure`, `SpinZEnclosures`)
- D / SPINZ: `isl:finite` (`isl_finite_derivative`, certificate hypotheses as for `isl:main`)

**`spinning_s4.tex`** (14)
- D / SPIN4: `s4:S4`, `s4:4.4`, `s4:2.1`, `s4:2.2`, `s4:2.3`, `s4:2.4`, `s4:3.3`, `s4:3.4`, `s4:4.1`, `s4:4.2`, `s4:4.3`, `s4:5.1`,
  `s4:5.2`, `s4:6.1`

**`upper_transfer.tex`** (20)
- D / UTW: `ut:Z`, `ut:P`, `ut:Phi`, `fw:FWM`, `fw:SDp`, `ut:W`, `ut:ID`, `ut:G`, `ut:V` (`uc:V`), `ut:E`
- D / UTP: `ut:II`, `ut:R`, `ut:T`, `ut:IIF`, `ut:I`, `ut:III`, `ut:Vac`
- D / T2: `ut:T2`, `wone:clark`, `ut:ideal`

**`virasoro_two_level.tex`** (3)
- P / TL: `gt:hb`
- D / TL: `gt:2.1`, `gt:2.4` (`gt:2.5`, `gt:2.6`)

**`modular_bootstrap_gap_proof.tex`** (2)
- D / FIVEU: `thm:spinless-expansion` (both inequalities at Virasoro, `c`-centred form `spinless_expansion_physical`)
- D / FIVEW: `thm:fixed-weight-expansion`

Files with no stated result: `modular_bootstrap_main.tex`, `five_term_roadmap.tex`, `spinning_airy_moment_proof.tex`,
`spinning_integer_poincare.tex`, `spinning_integer_multipliers.tex`. Totals: 267 results; done 193, partial 38, planned 4, not
planned 7, recalled 25 (recounted by script from the rows above).

## Appendix B. Calibration (lines of Lean under `FormalResearch/ModularBootstrap/`, `master` `80d61662`, measured with `find ... -name '*.lean' | xargs cat | wc -l`)

| directory | files, lines | directory | files, lines |
|---|---|---|---|
| `FiveTerm/` (`Upper*` 870 files 173.6k, `Lower*` 75 files 57.9k, `Outer*` 24 files 13.8k, `Virasoro*` 29 files 8.0k, other 29 files 8.9k) | 1,027 files, 262.1k | `Upper/` (Ramped 21.1k, Window 14.8k, Holes 11.1k, Comb 10.7k, Saddle 8.6k, Assembly 4.8k, Hankel 4.8k, Rigidity 4.6k, Positivity 4.5k, Membership 3.6k, Design 3.5k, Bump 2.3k) | 213 files, 94.2k |
| `Spin/` | 79 files, 67.0k | `Mixtures/` | 134 files, 45.3k |
| `Integrality/` | 73 files, 24.8k | `FixedWeightBand/` | 61 files, 21.6k |
| `TwoLevel/` | 88 files, 18.4k | `Contour/` | 8 files, 12.5k |
| `Duality/` (with `Primal/`) | 39 files, 12.4k | `ConcreteBootstrap/` | 16 files, 11.5k |
| `Blowup/` | 14 files, 8.8k | `FoldTip/` | 31 files, 17.7k |
| `Crossing/` | 8 files, 7.5k | `Stability/` | 10 files, 7.2k |
| `PoissonJensen/` | 5 files, 7.2k | `FixedWeightTip/` | 3 files, 6.7k |
| `ChartGeometry/` | 4 files, 6.4k | `Chart/` | 7 files, 6.3k |
| `WeightAxioms/` | 5 files, 5.4k | `SlitStrip/` | 6 files, 4.7k |
| `Rigidity/` | 18 files, 4.5k | `LP/` | 15 files, 4.4k |
| `StripMultiplier/` | 3 files, 3.8k | `StripBand/` | 3 files, 3.6k |
| `ComplexBessel/` | 4 files, 2.9k | `FixedWeight/` | 6 files, 2.9k |
| `TipFront/` | 4 files, 2.7k | `Bessel/` | 9 files, 2.0k |
| `Mellin/` | 2 files, 1.0k | `Integration/` | 3 files, 0.5k |
| total `ModularBootstrap/` | 1,888 files, 666.3k | | |

Other: `TwoEdgeBootstrap/` 4.0k, `Special/Airy*` 53.3k (Paper I). The Virasoro upper half (`FiveTerm/Upper*`, 173.6k lines) is the calibration for any FIVE-W estimate.
