# HB1: Theorem HB (`gt:hb`) clause map

Paper: `virasoro_two_level.tex` Theorem HB (`gt:hb`), parts (1) and (2), and its assembly paragraph; `lower_o1_two_edge.tex`
`wone:ftlfw`, `wone:genlower`.  Lean: `Mixtures/{CommonSourceProblem,SourceHBLimits,HBTheorem,HBTheoremSeq}.lean`.

Notation: `C : CommonSource` (a fixed-weight problem is `CommonSource.ofProblem prob`; an atomic Laplace-positive dominated
source is `CommonSource.ofCriterion`), `D : ShellHBData` (strict level; `ShellHBData.ofAiryPQHB hHB` for every real
`(P, Q_HB)` with `Q_HB + iP` Hermite-Biehler; `D.S` = the top `m_0` zeros of `N`, `D.tm = z_{m_0}`), `F : HBSiteFamily D`
(prescribed sites, offsets `o(c^{1/3})`), `B = F.B C c`, `X = hbSiteSet D (F.s c)`.

## Part (2), `m_0 >= 2` (and `m_0 = 1` with no site)

| clause of `gt:hb`(2) | Lean | status |
|---|---|---|
| `B_n` attained by a crossing measure; exclusion above `B_n`; first support point | `src_hb_attained`, in `HBLevelStatement` 1 | proved, `CommonSource` |
| locally finite atomic, supported on the zero set of a common analytic weak extremal (`ds:E`, `ds:primal`) | `theorem_primal_src` at `F = X`, `HBLevelStatement` 2 | proved |
| equals the infinite-order constrained derivative LP limit (`ds:LP`) | `src_hb_lp_limit`, `HBLevelStatement` 3 | proved (new) |
| equals the constrained weak infimum (`int:hb-reserve`(c)) | `int_hb_reserve_weak`, `HBLevelStatement` 4 | proved |
| linear ray reserve below `B_n` (`int:hb-reserve`(a), (b)) | `int_hb_reserve_lower`, `int_hb_reserve_measure`, `HBLevelStatement` 5 | proved |
| `B_n = xi c - c_* z_{m_0} c^{1/3} + o(c^{1/3})` | `src_hb_threshold`, `HBLevelStatement` 6 | proved |
| bounded offsets: `B_n >= xi c - c_* z_{m_0} c^{1/3} - D_-(P,Q,R_off)` (`wone:ftlfw`) | `src_hb_lower_bdd`, `HBLevelStatement` 7 | proved (new); zero vacuum slack |
| `mu_{nu_j} -> sum omega_k delta_{z_k}` vaguely (sequences of crossing measures on `X_{tau_j}`) | `src_hb_vagueLimit` | proved |
| every prescribed site has positive mass, normalised weight `-> omega_i` | `src_hb_occupancy`, `src_hb_atom_tendsto` | proved |
| tests `>= 0` on `X_{tau_j}`, `tau_j <= ... + o(c^{1/3})`, converge locally uniformly and in `L^1` to `Phi_N` (`bl:norm`) | `gt_hb_blnorm_src` (from `hb_blnorm_s_src_sites`) | proved, weak feasibility (zero slack) |
| every fixed HB cluster is a single atom, common locations, simple or double extremal zeros; inactivity of extra sites in positive lobes (`dsl:hb-clusters`) | every `CommonSource`, every strict level: `gt_hb_clusters_src`, `gt_hb_clusters_prescribed_raw_src`, `gt_hb_clusters_inactive_src` (`Mixtures/HBClustersSrc`, from `hb_clusters_src` etc. in `Mixtures/HbSrc*`); fixed weight: `gt_hb_*_fixedWeight` (`Mixtures/HBClustersFW`, the `ofProblem` case) | proved |
| integer degeneracies attain the threshold up to `exp[-L n + O(n^{2/3})]` (`int:hb-integer`), integer optimum attained, every prescribed site has mass `>= 1` | every `CommonSource`, every strict level: `int_hb_integer_gap`, `int_hb_integer_optimiser` (`Integrality/HBIntegerGap`); fixed weight: `int_hb_integer_gap_fixedWeight` (`fixedWeightCommonSource`, the `ofProblem` case) | proved |
| cluster-mass equivalents and exponential concentration at the terminal and subsequent HB nodes (`int:hb-integer`, `dsl:hb-mass`) | every `CommonSource`, every strict level, sequences `c_n -> infinity`: `int_hb_integer_clusters_src` (`Integrality/HBIntegerClusters`), from `gt_hb_near_raw_*_exp_src`, `gt_hb_shrinking_raw_*_src` and the gap bound; fixed-window limit for `k >= m_0` and the window `e^{-alpha n}` for `alpha < L` (terminal) or `alpha < L/2` (subsequent) | proved; the prescribed-site raw masses (`dsl:hb-raw`) are not covered; fixed weight: `int_hb_integer_clusters_fixedWeight` (`CommonSource.ofProblem prob`) |

## Part (1), `m_0 = 1`

| clause | Lean | status |
|---|---|---|
| `T_opt = xi n + A_opt n^{1/3} + O(1)` | `pmix_o1_common`, `gt_hb_one_src` | proved |
| attained by locally finite atomic crossing measures on the zero set of a common analytic weak extremal | `gt_hb_one_src` (`HBLevelStatement C airy F`, `B = T_V`) | proved |
| equals the infinite-order derivative LP limit | same (`thrInfS = ofReal T_V`); also `ds_LP_iii_src` | proved |
| weak infimum for large `n` (`int:strict-weak`) | `src_T_weak_eq_T_V` | proved (new) |
| vague convergence to `mu_A` (`sr:Sigma`) | `gt_hb_one_vagueLimit` | proved |
| `L^1` and Hurwitz rigidity (`rig:R`) | `L^1` and locally uniform convergence of profile and derivative: `gt_hb_blnorm_src` at `D = airy` (`airy_blnorm_s_src`); `Att` from an upper threshold for sources: `att_of_upper_threshold_src`; `(R1)` under `Att` for sources (chart variable): `rig_R1_src` (`Mixtures/SourceRigidityAtt`); `(R2)` and `(R3)` for sources in the chart variable: `rig_R2_src`, `rig_R3_src` (`Mixtures/SourceRigidityChart`; `(R3)` without the reality of the zero near `a_1`). The abstract `rig:R` (`Rigidity/AiryRigidity`, `Att` a hypothesis) and the fixed-weight instance (`FixedWeightTip`, affine tip) exist; for sources the full-line `(R2)` is proved: `rig_R2_full_src` (`Mixtures/SourceRigidityFull`: `∫_ℝ |Φ_c - Φ_*| → 0` and no escaping mass outside `|s| > R`, via the Langer reparametrisation `Mixtures/SourceRigidityLangerShift` and `Mixtures/SourceRigidityFullMeasure`); the affine-tip identification and the `RigidityFamilyPackage` are not formalised (they need a source Proposition T) | partial |
| real optimisers have exact one-level Airy clusters, unconditional first-atom asymptotic (`sr:single-level`) | fixed weight, `(H_w)`: `one_level_clusters`, `one_level_near_opt_mass`; `CommonSource`: `sr_single_level_src_a`, `sr_single_level_src_b`, `sr_single_level_src_b_asym`; positive mixtures: `sr_single_level_mixture_{a,b,asym}` (offset `b = T_V - T_*`) | proved except the exact first atom with `b = c_0^*` (FIVE-W `ctu:main`) |

## `wone:ftlfw`, `wone:genlower`

* `wone:ftlfw` at every strict level, every `(w, Q)` of `(H_w)` and every `CommonSource`, bounded offsets, **zero vacuum
  slack** (`C_vac = 0`): `ftlfw_hb`, `ftlfw_hb_commonSource`, `ftlfw_hb_mixture`.  For every real HB pair take
  `D := ShellHBData.ofAiryPQHB hHB`.  Open: the slack form `C_vac > 0` at every `m_0` (abstract side in
  `TwoEdgeBootstrap/WeakFeedback`; the `Blowup/SlackFeasible` and `Mixtures/SourceSlack` slack tests exist for the `bl:norm`
  side only), real `w`.
* `wone:genlower`(1) zero slack: `fixedWeightLowerBoundInput_of_problem`, `ft_commonSource_twoEdge`.  `wone:genlower`(2) zero
  slack, uniform for `A_1` in a compact subset: `theorem_W1prime_two` (fixed weight).  For a `CommonSource`, zero slack at
  each fixed `A_1 < A_opt`: `theorem_W1prime_two_fixed_src` (`Mixtures/SourceClarkTwoLevel`), from `ftlfw_hb_commonSource` at
  `D = ShellHBData.clark` with the identifications `shellClark_S_eq` (`D.S = {clarkNode α 1, clarkNode α 2}`) and
  `shellClark_tm_eq` (`D.tm = clarkNode α 2`).  Uniform form: `genlower_two_src` (`Mixtures/SourceClarkUniform`), zero slack, uniform for `A_1` in a compact `J`, for every `CommonSource`. Built from: (i) `yvInputForSrc_uniform` (`Mixtures/SourceYVUniform`); (iv) `lemmaQSrc_part1_uniform` (`Mixtures/SourceLemmaQUniform`; part (3) is `LemmaQSrcData.part3`, first-level free); (ii) `quad_arc_boundClarkSrc` and `ClarkArcSrcData` (`Mixtures/SourceClarkArc`); (b) `hbNodeSum_clark_eq` (`Mixtures/SourceClarkNodeSum`, `D/N'^2 = 1/K` at the zeros, zeros in the disc are the nodes); (a) `pnodes_lb_and_thetaClark_src`, `pnodes_lb_and_thetaClark_uniform_src` (`Mixtures/SourceClarkNodes`); (c) the zero-slack Clark instance was retired (the vacuum-slack form is `bootstrapWeakHB_of_YVForClassSrc`, `Mixtures/SourceClarkWeakInstance`); (d) `twoEdgeInstance_of_YVForClassSrc` and `genlower_two_src` (`Mixtures/SourceClarkUniform`). `theorem_W1prime_two` and `theorem_W1prime_two_fixed` are re-derived from the source forms through `ofProblem_isWeaklyFeasible_iff` (`TwoLevel/TwoLevelLower`). Still open for `wone:genlower` as a whole: the slack form `C_vac > 0` of (1) and (2).

Vacuum-slack port (`wone:slack`, branch `lean-p2-slack`; slack test `ShiftSource.IsSlackFeasible src a T η g`:
`∫₀^∞ gV ≤ η M[g]`, `g ≥ 0` on `[T,∞)`, `0 < M[g]`, defined in `Mixtures/SourceVacSlack`; zero slack is
`IsWeaklyFeasible` via `ShiftSource.IsWeaklyFeasible.toSlackZero` and `LemmaQSrcData.isSlackZero`).  Done, each with
the zero-slack caller updated:
* `LemmaQSrcData.part3` takes `IsSlackFeasible … η`: the negative half-mass is `(1-η)/2`, the tail bound `δ_lobe + η`
  (`Mixtures/SourceLemmaQ`);
* `deltaLobeSrc_gap_of_common_slack` (`η ≤ 1/4`, lobe threshold `1/4`); `deltaLobeSrc_gap_of_common` is its `η = 0` case
  (`Mixtures/SourceLemmaQGap`);
* `line_boundSrc_thr_slack`, `line_boundSrc_slack` (`+ η` in the line bound, the only place the sign is consumed
  besides the band sums); `line_boundSrc_thr`, `line_boundSrc` re-derived at `η = 0`;
* `band_sums_le_src_thr_slack`, `band_sums_le_src_slack` (`B₂ ≤ 2 + η`); `band_sums_le_src`, `band_sums_le_src_thr`
  re-derived at `η = 0`;
* in place (hypothesis type `IsSlackFeasible … η`, no change of conclusion): `bandB1Src_nonneg_thr`, `bandB2Src_nonneg_thr`,
  `bandB1kSrc_nonneg`, `bandB1Src_le_B1k`, `uT_range_of_violator_src`, `pnodes_lb_and_thetaSrc`, `pnodes_lower_aux_src`,
  `quad_arc_bound_core_src`, `quad_arc_boundSrc`, `quad_cov_pt_src`, `quad_unc_pt_src`, and the HB arc/core callers.

Done since (branch `lean-p2-slack`): (a) the YV input `YVInputAtForSrcThr` quantifies over slack tests (its proof and
`lemma_Z_W_band` use only the test class and `cardyNorm > 0`); (b) `bootstrapWeak_of_YVForSrc` (`Mixtures/SourceNodes`) is the
Airy instance as a `BootstrapWeakCore` with `η_vac = η`, `C_N = tebLambdaN P 0`, `θ = tebThetaHB P 0`,
`a_N = κ*/(4w*)`, `C_L = 5 C_fb`; it replaces the zero HB instance, which had one user.  The single-`θ` bound now holds
for every `k ∈ [k_0, R/5]` (`pnodes_lb_and_thetaSrc`, power bound `1/4` by Bernoulli); (c) `twoEdgeSub_of_YVForSrc`
(`Mixtures/SourceO1Lower`) gives chart coverage and `SubViolators` for `CommonSourceSlackFeasible C.src C_vac`, with the lobe
function `δ'(c) = C_gap e^{-κc} + C_vac c^{-1/3}` in `teb_quant_c1_typeII`; `FoldTip.TwoEdgeSub.ft_sub` with `Υ ≡ 1` gives
`ft_commonSource_twoEdge_slack` (**genlower(1) with slack for `CommonSource`**); (d) `ft_commonSource_twoEdge` (zero) is
re-derived at `C_vac = 0` with its statement and guard.

Done with slack (branch `lean-p2-slack3`), each with its zero-slack re-derivation (same name, statement and guard):
* **genlower(2) with slack** (`Mixtures/SourceClarkUniformSlack`): `genlower_two_src_slack`, uniform for `A₁` in a compact
  `J`, for tests with `IsSlackFeasible (c'/12) T₂ (C_vac c'^{-1/3}) g`.  Built from the slack Clark instance
  `bootstrapWeakHB_of_YVForClassSrc` (`Mixtures/SourceClarkWeakInstance`, on `bootstrapWeakHB_core_src`,
  `Mixtures/SourceHBWeakCore`, with `θ = tebThetaHB P W_top`, `a_N = κ_*/(512 w_*)` from the every-`k` Clark bound
  `pnodes_lb_and_thetaClark_src`), the shared `(P, W_top)`, `SubViolators` with `Υ ≡ 1` (`twoEdgeInstance_of_YVForClassSrc`),
  and `ft_sub_uniform` (`FoldTip/TwoEdgeSubUniform`: Proposition FT-Sub with the explicit remainder).  `genlower_two_src`
  (`Mixtures/SourceClarkUniform`) is the `C_vac = 0` case.  `lemmaQSrc_part1_slack` is in `Mixtures/SourceLemmaQUniform`.
* **ftlfw with slack** (`Mixtures/SourceHBSlackMain`): `ftlfw_hb_commonSource_slack` for every strict HB level `D`,
  `C_vac ≥ 0`, through `twoEdgeInstance_of_YVForHBSrc_slack` (`ChartCoverage` and `SubViolators` for `HBFeasibleSlackSrc`)
  and `ft_sub_uniform`; `D.Q = 0` through `ft_commonSource_twoEdge_slack`.  The slack HB instance
  `bootstrapWeakHB_of_YVForHBSrc` (`Mixtures/SourceHBWeakInstance`) uses `θ = hbThetaW D`, `a_N = hbANW D`.
  `ftlfw_hb_commonSource` (`Mixtures/SourceHBMain`) is the `C_vac = 0` case.
* **Every-`k` Hermite--Biehler node bound** (`FixedWeightBand/HBNodesAllK`): the Bernoulli terminal power of
  `hb_nodes_theta` (`(1 + t_{m₀}/R)^{k₀+1} ≥ 1/2`, valid only for `2(k₀+1)|t_{m₀}| ≤ R`) is replaced, for `k ≤ R/5`, by
  `exp(-(7/30)|t_{m₀}| - 7/72)` (`hb_pow_tm_allk`, from `pow_one_add_ge_exp`); `hb_nodes_theta_allk` then holds with
  `θ ≤ c_t κ_* w_{m₀}/(4 e^{M_S+1} C₁ (W_top+1))`.  For `|t_{m₀}| > 5/2` the fixed Clark-type constant does not
  transfer, so the HB slack instance uses the smaller `θ` (`hbThetaW`); the core takes `θ` and `a_N` as parameters.

Deviations from the step plan (recorded in the commit messages): (i) the zero-slack core and the zero instances were
retired (their `BootstrapHBInstance` `P_theta_bound` fixed `κ_*/(4w_*)` at `k_0`, which the every-`k` weak bound cannot
supply; no headline used them); (ii) `twoEdgeInstance_of_YVForClassSrc` takes `C_vac` as a parameter
(the zero version is replaced); (iii) `lemmaQSrc_part1_slack` lives in `Mixtures/SourceLemmaQUniform` (an import cycle
`SourceClarkTwoLevel → SourceHBMain` forbids the Clark file), and `TwoLevelFeasibleSrc` / `HBFeasibleSrc` are replaced by
`TwoLevelFeasibleSlackSrc` / `HBFeasibleSlackSrc` (vacuum error inside the set).

Still open for the slack chain: the `C_vac`-dependence of the constants is not made explicit (all statements are `∃`);
`theorem_W1prime_two` and `theorem_W1prime_two_fixed` are unchanged; `int:hb-integer`, real `w`, and the
`bl:norm` slack clauses of `gt:hb` are outside this lane.


## Out of scope here: exact statements

* `dsl:hb-clusters` and `dsl:hb-mass` for sources: done at every strict level.  The argument is proved once for a `CommonSource`
  (`Mixtures/HbSrcSetup`, `HbSrcCanonical`, `HbSrcExtras`, `HbSrcClusters`, `HbSrcMassMoments`, `HbSrcMassWindow`,
  `HbSrcMassOffNode`): the `FixedWeightProblem`-specific inputs were replaced by their source analogues `psiTildeSrc C.src`,
  `IsSourceWeakExtremalOn C.src`, `theorem_primal_src` / `theorem_E_b_compact_src` (canonical primal measure), `hb_blnorm_src`
  with `LemmaQSrcData` (the `bl:norm` input), `spectralMeasureSrc`, `src_cardyV_mul_jAiry_asymp` with the amplitude `C.src.ampl`
  (the amplitude of `pmix:dominated`), and the fixed-weight `hb_clusters`, `hb_clusters_prescribed_raw`, `hb_clusters_inactive`,
  `hb_mass_{first_moment,second_moment,off_node}` are derived from them through `CommonSource.ofProblem` (`Mixtures/HbSrcBridge`).
  `shellHbClusterData D K` (`Duality/Primal/HbClusterDataShell`) is `HbClusterData (shellHBToHermiteBiehlerData D)` for every `D`
  and window; the inputs `hs_pos`, `hs_tend`, `hB_tend`, `hvag` are `hbSites_pos`, `hbSites_tend`, `hbSitesSrc_B_tend`
  (`src_hb_threshold_seq`), `hbSitesSrc_vague` (`src_hb_vagueLimit`), and the headlines are `gt_hb_*_src` (`Mixtures/HBClustersSrc`) and
  `gt_hb_*_fixedWeight` (`Mixtures/HBClustersFW`).  Still missing for `dsl:hb-mass`: the shrinking-window and fixed-window raw-mass
  clauses (`dsl:hb-shrinking-raw`, `dsl:hb-near-raw`), at fixed weight and for sources.
* `int:hb-integer` (INT-3HB): done in `Integrality/HBIntegerGap` (gap, attainment, positive site masses) and `Integrality/HBIntegerClusters` (`int_hb_integer_clusters_src`: cluster-mass equivalents and exponential concentration at the terminal and subsequent nodes `k >= m_0`, from `gt_hb_near_raw_*_exp_src` and `gt_hb_shrinking_raw_*_src`); the prescribed-site raw masses (`dsl:hb-raw`) are not covered.
* FIVE-W (`c_0^*`): not used by `gt:hb`; only by the exact first atom of `sr:single-level` and `pmix:liminf`.
