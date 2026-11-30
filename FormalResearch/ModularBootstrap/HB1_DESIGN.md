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
| every fixed HB cluster is a single atom, common locations, simple or double extremal zeros; inactivity of extra sites in positive lobes (`dsl:hb-clusters`) | fixed weight, every strict level: `gt_hb_clusters_fixedWeight`, `gt_hb_clusters_prescribed_raw_fixedWeight`, `gt_hb_clusters_inactive_fixedWeight` (`Mixtures/HBClustersFW`); sources: none | proved for `FixedWeightProblem`; **missing input (PA2 port)** for `CommonSource` |
| integer degeneracies attain the threshold up to `exp[-L n + O(n^{2/3})]` (`int:hb-integer`) | none | **missing input (INT-3)** |

## Part (1), `m_0 = 1`

| clause | Lean | status |
|---|---|---|
| `T_opt = xi n + A_opt n^{1/3} + O(1)` | `pmix_o1_common`, `gt_hb_one_src` | proved |
| attained by locally finite atomic crossing measures on the zero set of a common analytic weak extremal | `gt_hb_one_src` (`HBLevelStatement C airy F`, `B = T_V`) | proved |
| equals the infinite-order derivative LP limit | same (`thrInfS = ofReal T_V`); also `ds_LP_iii_src` | proved |
| weak infimum for large `n` (`int:strict-weak`) | `src_T_weak_eq_T_V` | proved (new) |
| vague convergence to `mu_A` (`sr:Sigma`) | `gt_hb_one_vagueLimit` | proved |
| `L^1` and Hurwitz rigidity (`rig:R`) | `L^1` and locally uniform convergence of profile and derivative: `gt_hb_blnorm_src` at `D = airy` (`airy_blnorm_s_src`); `rig:R` itself is `Rigidity/AiryRigidity` (abstract, `Att` a hypothesis), not instantiated for sources | partial |
| real optimisers have exact one-level Airy clusters, unconditional first-atom asymptotic (`sr:single-level`) | fixed weight, `(H_w)`: `one_level_clusters`, `one_level_near_opt_mass`; sources: none | **missing input (PA2, FIVE-W for the exact first atom)** |

## `wone:ftlfw`, `wone:genlower`

* `wone:ftlfw` at every strict level, every `(w, Q)` of `(H_w)` and every `CommonSource`, bounded offsets, **zero vacuum
  slack** (`C_vac = 0`): `ftlfw_hb`, `ftlfw_hb_commonSource`, `ftlfw_hb_mixture`.  For every real HB pair take
  `D := ShellHBData.ofAiryPQHB hHB`.  Open: the slack form `C_vac > 0` at every `m_0` (abstract side in
  `TwoEdgeBootstrap/WeakFeedback`; the `Blowup/SlackFeasible` and `Mixtures/SourceSlack` slack tests exist for the `bl:norm`
  side only), real `w`.
* `wone:genlower`(1) zero slack: `fixedWeightLowerBoundInput_of_problem`, `ft_commonSource_twoEdge`.  `wone:genlower`(2) zero
  slack, uniform for `A_1` in a compact subset: `theorem_W1prime_two` (fixed weight).  For a `CommonSource` the pointwise
  (non-uniform) form is `ftlfw_hb_commonSource` at `D = ShellHBData.clark`; the uniform form needs a source port of
  `bootstrapParamsForClark` / `pnodes_lb_and_thetaClark_uniform` and the identification of `D.S`, `D.tm` of `ShellHBData.clark`
  with `clarkNode (clarkAngle u_1)`.

## Out of scope here: exact statements

* `dsl:hb-clusters` and `dsl:hb-mass` for sources.  Fixed weight is done at every strict level: `shellHbClusterData D K`
  (`Duality/Primal/HbClusterDataShell`) is `HbClusterData (shellHBToHermiteBiehlerData D)` for every `D` and window; the inputs
  `hs_pos`, `hs_tend`, `hB_tend`, `hvag` of `hb_clusters`, `hb_clusters_prescribed_raw`, `hb_clusters_inactive`,
  `hb_mass_{first_moment,second_moment,off_node}` are `hbSites_pos`, `hbSites_tend`, `hbSites_B_tend` (`src_hb_threshold_seq`),
  `hbSites_vague` (`src_hb_vagueLimit`), and the headlines are `gt_hb_*_fixedWeight` (`Mixtures/HBClustersFW`).  For a
  `CommonSource`: missing is the port of `Duality/Primal/HbClusters*`, `HbMass*`; what is `FixedWeightProblem`-specific there is
  the u-chart density `psiTilde prob`, `IsWeakExtremal prob`, the primal canonical measure `hb_canonical_primal` (`theorem_primal`,
  `theorem_E_b_compact`; source analogues `theorem_primal_src`, `duality_E_b`), `hb_blnorm` with
  `UniformPropositionPData.of_problem` (source: `hb_blnorm_s_src_sites`, s-variable form with `LemmaQSrcData`), and the Cardy
  asymptotics `cardyV_mul_jAiry_asymp`, `cardyV_mul_jAiry_window_ratio` with amplitude `prob.nullPoly` (source: the amplitude of
  `pmix:dominated`); `spectralMeasure prob` is `spectralMeasureSrc` for `ShiftSource.ofProblem prob` by `rfl`.  Also missing for
  `dsl:hb-mass` at fixed weight: the shrinking-window and fixed-window raw-mass clauses (`dsl:hb-shrinking-raw`, `dsl:hb-near-raw`).
* `int:hb-integer` (INT-3): the HB-site analogue of `int:main`; gap `exp[-L(xi_*) n + O(n^{2/3})]`.
* FIVE-W (`c_0^*`): not used by `gt:hb`; only by the exact first atom of `sr:single-level` and `pmix:liminf`.
