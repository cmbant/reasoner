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
| `L^1` and Hurwitz rigidity (`rig:R`) | `L^1` and locally uniform convergence of profile and derivative: `gt_hb_blnorm_src` at `D = airy` (`airy_blnorm_s_src`); `Att` from an upper threshold for sources: `att_of_upper_threshold_src`; `(R1)` under `Att` for sources (chart variable): `rig_R1_src` (`Mixtures/SourceRigidityAtt`); `(R2)` and `(R3)` for sources in the chart variable: `rig_R2_src`, `rig_R3_src` (`Mixtures/SourceRigidityChart`; `(R3)` without the reality of the zero near `a_1`). The abstract `rig:R` (`Rigidity/AiryRigidity`, `Att` a hypothesis) and the fixed-weight instance (`FixedWeightTip`, affine tip) exist; for sources the full-line `(R2)` (mass outside the chart window), the affine-tip identification and the `RigidityFamilyPackage` are not formalised (they need a full-line source functional and a source Proposition T) | partial |
| real optimisers have exact one-level Airy clusters, unconditional first-atom asymptotic (`sr:single-level`) | fixed weight, `(H_w)`: `one_level_clusters`, `one_level_near_opt_mass`; sources: none | **missing input (PA2, FIVE-W for the exact first atom)** |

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
  `shellClark_tm_eq` (`D.tm = clarkNode α 2`).  Uniform form (`genlower_two_src`, open): done for `CommonSource`: (i) `yvInputForSrc_uniform` (`Mixtures/SourceYVUniform`), (iv) `lemmaQSrc_part1_uniform` (`Mixtures/SourceLemmaQUniform`; part (3) is `LemmaQSrcData.part3`, first-level free), (ii) arc part `quad_arc_boundClarkSrc` (`Mixtures/SourceClarkArc`, constant `C_0/(30√π)` from `clark_good_circle_uniform`). Still open, item (iii): the source port of `bootstrapHB_of_YVForClark` / `twoEdgeInstance_of_YVForClark` with Clark constants (a source `bootstrapParams` with `pnodes_lb_and_thetaClark_uniform`-type bounds for generic `Ψ`), and the identification `hbNodeSum (ShellHBData.clark hα) = pNodesClark` (the weights `D/N'^2 = 1/K` at the zeros, and `hbZerosInDisc` = the nodes `z_n`, `n ≤ N`). `theorem_W1prime_two_fixed` is re-derived from the source form through `ofProblem_isWeaklyFeasible_iff`; `theorem_W1prime_two` (uniform in `J`) stays fixed-weight until (iii) lands. The earlier list (for the record): the source port of
  `twoEdgeInstance_of_YVForClark` (`FixedWeightBand/BootstrapClarkMain`) and `bootstrapHB_of_YVForClark`, with (i) a source
  band input uniform in `A_thr ≤ secondLevelAThr` (the source analogue of `LemmaQData.yvInputForW_uniform`, which is short:
  it enlarges `c_0` to the cap), (ii) source Clark arc data uniform in `α` (`ClarkArcData` is `prob`-indexed), (iii) the
  prob-free Clark uniform lemmas `teb_quant_c1_clark_typeII_firstLevel`, `clark_uT_close_firstLevel`,
  `pnodes_clark_constants_uniform`, `exists_sin_lower_clarkAngle`, now applicable through the two identifications, and (iv)
  source versions of `lemmaQ_general_part1At`/`part3At` uniform in the first level.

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
