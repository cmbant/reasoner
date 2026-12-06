# SPIN-Z route: dependency outline of `isl:main`, `isl:finite`, `spinnotes:L8a`

**Status:** the route's targets are all proved, with `SpinZAuxEnclosure` and `SpinZEnclosures` (the ENC items) as hypotheses; alternative routes marked blocked were not needed. The current status and module map are in `SPINZ_PARTL_PLAN.md`; this file keeps the original dependency outline, whose DONE / NEW / open tags are those of the run that wrote each entry.

Source: `CFT/modular_bootstrap/paper/spinning_integer_overview.tex` (`isl:main`, `isl:finite`) and the inputs
`spinning_integer_{poincare,multipliers,exact_slope,liouville}.tex`; K3 and the real collar are in
`notes/tex/spinning_integer_alternative_proofs.tex` and are **not** inputs of the paper's proof.
Legend: **EX** existing Lean (declaration), **ENC** enclosure field of `SpinZEnclosures` (assumed, `Spin/SpinZEnclosures.lean`),
**DONE** proved in SPIN-Z run 1, **NEW** to prove (statement given). Sizes: S small, M medium, L large.

## 0. What is and is not in Lean already

* `spinDeltaInt c = a + spinThrInf (SpinTestClass a) integerSpinCone a` (`Spin/Defs`) is the paper's `Delta_best^{Abar}(Omega_0^Z)`
  (real positive weights, **integer spin** `t_L - t_R in Z`).  `int_cont_spin` (`SpinContMain`) concerns **integer multiplicities,
  continuous spin** (`spinDeltaBestInt`): a different object; it does not give `isl:main`.
* There is no Lean for Poincare series / Kloosterman sums / Narain theta functions / `PSL(2,Z)` averaging, the objects behind
  L.1-L.3 (the signed Liouville reference).  This is the bulk of the NEW work (steps 2.1-2.5).
* Spinless constants and the upper end: `spinS4` (`Spin/SpinS4Assembly`: `Delta_best n <= n/Lambda_V + A_opt n^{1/3} + C_+`),
  `corollary_E1_exact_gap`, `spinDSD_cone` (`Spin/SpinD2SD`: attainment and `T_B <= T_V` for every closed swap-invariant `Omega
  subseteq E_B`, any `B >= 0`), `spinLiftTToR_mem_SpinTestClassJ` (`B subseteq Abar`), `certifiedThr_set_nonempty`.

## 1. The sandwich of `isl:main` (the easy half)

1.1 **DONE** (`Spin/SpinZAssembly`) cone and class inclusion `Delta^{Abar}(Omega_0^Z) <= Delta^B(Omega_{-eta}^Z)` for every
    `eta >= 0` (`spinThrInf_int_le_certified`), `Delta^B := spinDeltaBestReal a (spinIntSet a eta)`.
1.2 **DONE** `Delta^B(Omega_{-eta}^Z) <= Delta_best^{spinless}(c)` (`certifiedThr_le_Delta_best`, from `spinDSD_cone` with `F = empty`,
    `corollary_E1_exact_gap`), given `T_B > 0`.
1.3 **EX** `Delta_best^{spinless}(c) <= n/Lambda_V + A_opt n^{1/3} + C_+` (`spinS4`, `C_+` independent of `eta`).
1.4 **DONE** attainment and "largest primary gap of a positive crossing measure on the cone" (`spinDSD_cone` clause; `IsGreatest`,
    swap-invariant attaining measure), for `T_B > 0`.  The paper's phrase "full `SL(2,Z)` crossing" is the Lean
    `SpinCrossingMeasureOn` (integer spin gives `T`, analytic continuation of the thermal equations gives `S`).
1.5 **DONE** (run 2; `Spin/SpinZWider`, `SpinZWiderEval`, `SpinZHMajHolo`) `C = Abar`, `0 <= eta < 1/2`:
    `spinWiderIntThr_sandwich` (`T^{Abar}(Omega_0^Z) <= T^{Abar}(Omega_{-eta}^Z) <= T^B`) and `isl_main_Abar_of_lower`.  Needed the
    continuation of both generators of `B`: `spinEvalWider_lift_certified` (odd Laguerre products entire; the radial `hMaj a beta0 (t_L + t_R)`
    through `hMaj_exists_holo`, holomorphic on `Re z > -2a`, which covers the strip `Re 2a(b_L^2 + b_R^2) > -a`).  Non-emptiness of the
    wider set comes from the certified set (`certifiedThr_set_nonempty`), not from `spinS4`.
1.6 **DONE** (run 2; `Spin/SpinZFinite`) `isl:finite`(a): `isl_finite_a_of_lower` (`IsGreatest` at `eta = 1/2` with `B`, then 1.2-1.3).

`isl:main` = 1.1-1.6 + the lower bound `LowerBound` below.  The Lean headline is
`isl_main_of_lower (hL : SpinZLowerBound) : ...` (run 1); the final `isl_main` is `isl_main_of_lower (spinZ_lower E A)`.

## 2. The lower bound `Delta^{Abar}(Omega_0^Z) >= n/Lambda_V + (A_opt - eps) n^{1/3}` (`SpinZLowerBound`)

Paper path (`spinnotes:L8` = `eq:L38`; `spinnotes:L4` the `(log n)^{2/3}` version, an intermediate step):

### 2.1 Test-class and pairing infrastructure (L.0a, L.0b)
* 2.1a `spinnotes:L0a`(1) weak Mehler continuity on `Abar`: **EX** `spinDV` (`sd:V`, `Spin/SpinD3V`).
* 2.1b `spinnotes:L0a`(2) `M_2`-density of odd Laguerre sums `L_odd` (hence of `B`) in `Abar`: **DONE** (`Spin/SpinZL0a{Strong,HS,MehlerAction,Gauss,Cayley}`: `spinZ_L0a_dense`, `spinZ_L0a_dense_certified`; all `a >= 2`; constructive route below; some `SpinD3V` helpers made public).
      Constructive route, no Hahn-Banach and no `L^1` dual (agy `spz-l0a`, checked): (I) `M_2[A_r Phi - Phi] -> 0` as `r -> 1`: apply the `sd:V`
      decomposition (`v_mehler_decomp`, `v_Dr_dom`, `vFr_fourier_pairing_bound`, whose constants are uniform over `D_4`-invariant `|h| <= M`) to the
      `r`-dependent tail sign `h = 1_{K_R^c} sgn(A_r Phi)`, plus dominated convergence on the box `K_R`; the naive bound `|A_r Phi| <= A_r |Phi|`
      fails at the axes (`V_1(0) = 0`), so Fourier oddness is essential. (II) fixed `r`: Hilbert-Schmidt `M_2[A_r g] <= B_{a,r} ||g||_2`; `Phi in L^1 cap L^inf`
      is approximated in `L^2` by even Gaussian sums (cutoff + 2D Weierstrass in `e^{-pi r^2}`), projected onto `D_4`-invariant Fourier-odd thermal
      differences `X^{sym}_{beta_L,beta_R}` (an `L^2` contraction fixing `Phi`); `A_r` maps `X^{sym}_{beta}` to `kappa kappa X^{sym}_{beta'}` exactly;
      each `X^{sym}` is an `M_2`-convergent odd Laguerre series (`spin_tensor_cayley_hasSum`, `abs_lagPsi_le`). The paper's Hahn-Banach proof stays in the TeX.
* 2.1c `spinnotes:L0b`(1) lattice trace `M[Phi] := int_{Omega_0^Z} |Phi| d(nu_V + B_eff) <= C_a M_2[Phi]`: **DONE** for all `a >= 2` (`Spin/SpinZ{NuV,NuVKernel,NuVLatticeSum,NuVBound,BeffBound}`: `nuV`, `muPlus`, `spinZ_L0b_part1`, `eq:L0c` as `spinTestClass_exp_decay`; agy `spz-nuv`, checked). Run 10 analysis, kept for the record:  `B_eff` is `narainBeff` (EX); `nu_V` exists only as the density `rhoV`, so `M[Phi]` first needs `nu_V` as a measure on the `(t_L, t_R)` plane (`sum_J rho_V(E,J) dE` at `t_L - t_R = J`, `r = sqrt(2 t)`).  The `B_eff` part is `eq:L0c` (`|Phi| <= C_3 M_2 e^{-(pi/6) sqrt(a)(|r_L|+|r_R|)}` from `spinS24`(1) at `theta = 1/8`: `I_{1/8} <= C_1 M_2` and `||grad Phi||_inf <= C_2 M_2`) plus a new Narain lattice sum `sum_{m,w} e^{-alpha sqrt(2E)} <= C_alpha (1+R)(1+1/R)` integrated against `g_sing` (`thermal_le` and `CSingE_lt_top` give only the weight `e^{-2 pi E}`, i.e. `Theta_R(i)`).  The `nu_V` part cannot use `eq:L0c` (the density grows like `e^{2 pi sqrt(a)(r_L + r_R)}`, faster than the decay): it needs the shell decomposition with the Schwartz `phi_R` (`hat phi_R = 1_{[-10R,10R]} * (1/R) 1_{[-R/2,R/2]} * g_{sigma_R}`), `spinS23` (`V_1(u_L) >= c_a e^{2 pi sqrt(a)|u_L|}`) and `spinS24`(1) at `theta = 1/7`, then Tonelli over shells.  `spinS21`, `spinS23`, `spinS24` are EX (`Spin/SpinS2xS2*`).
* 2.1d `spinnotes:L0b`(2) strip holomorphy of the 8-point differences `H^{(8,N,M)}_{Phi,j}`: **DONE (run 7)**: `Spin/SpinZH8Kernel` (`h8K_norm_le_V1`: `\|K_N(b,k;s)\| <= (4a+8pi^2) N V_1(s)` on `\|Im b\| <= 1/2`; `cosSqrt` entire; square-root lemma `exists_sq_root_im_le`) and `Spin/SpinZH8Holo` (`spinZ_H8_strip`): the Fourier form `h8F = -int Phi [K K - K K]` of `H^{(8,N,M)}_{Phi,j}` is holomorphic on `\|Im b\| < 1/2` (dominated differentiation and the Cauchy estimate, not Morera), bounded by `2(4a+8pi^2)^2 N^2 M_2` on the closed strip, and even. Run 8 adds `h8F_continuousOn_strip` (continuity on the closed strip `\|Im b\| <= 1/2`, by `continuousOn_of_dominated` with the `h8Integrand_norm_le` bound) and `h8F_conj` (`h8F(conj b) = conj(h8F b)` for real `Phi`, via `cosSqrt_conj`, `chiC_conj_real`, `h8K_conj`), both in `Spin/SpinZH8Holo`. Not formalised: the identification of `h8F` with the eq:L2 shift form (the `Phi-hat = -Phi` step is still used as the definition). `spinS24` is not used. **The eq:L2 step is DONE** (`Spin/SpinZH8Shift`: `h8F_eq_shift_real`, `h8F` equals the 8-point shift `h8Shift` (via `spinEvalT`) on real `b`; `spinZ_L0b_part2`, the full L.0b(2) statement for `a >= 2`; `eqOn_h8F_closedStrip_of_real`, uniqueness of the closed-strip extension). Blockers (ii)-(iii) were avoided via `spinG_eq_cosine_integral` (no cosine Fourier transform or pointwise inversion). A comparison with certified complex evaluations is not needed downstream. Needs no 2.2 (checked: the L.0b(2) proof uses only `Phi-hat = -Phi`, eq:F9 and the `V_1` bounds).
* 2.1e `spinnotes:L0b`(3) Poincare pairing and signed-reference pairing `int Phi d mu_ref = -Phi_vac` on all of `Abar`: the Poincare pairing `eq:L3` is **DONE** (`Spin/SpinZH8Poincare`, `Spin/SpinZH8Pairing`, via the shared layer `Poincare/*`: `rhoTot_eq_sum_rhoAB` (the `eq:L4` density is the four-term combination of the generic `rhoAB`), `poincareSum_psi8_expansion`, `spinZ_h8_thermal_crossing`, `spinZ_eqL3_oddLagSpan_strip` (all `a >= 2`, `N >= 1`), **`spinZ_eqL3_strip`** (`SpinTestClass a`, `a >= 100`, `6 | N`, `M >= 1`, `|Im b| <= 1/2`), `norm_h8F_le_muPlus` (`spinnotes:L2`(2) bound)); the signed-reference pairing (P6c, `Spin/SpinZRefCrossing`) is **DONE on the odd-Laguerre span**: `muRefPos/Neg` (the signed reference as a pair of positive measures; `B_eff` vs `B` via `integrable_and_integral_narainBeff_of_narainB`), `rhoV_add_rhoSigTail_eq_sum_rhoAB`, `spinZ_muRef_thermal_crossing` (`int X d mu_ref = -X_vac`, all real temperatures, `a >= 2`), `spinZ_muRef_pairing_oddLagSpan`, `spinZ_eqL13_oddLagSpan` (`eq:L13` without the unused `Phi_vac >= 0`); on all of `SpinTestClass a` it is proved conditional on `eq:L17` (`spinZ_muRef_pairing_of_sigmaErr_bound`), so the full class waits on `spinnotes:L3`(1)-(2) (`eq:L16`, `eq:L17`, not yet in Lean)
      by `M_2`-continuity from `L_odd` given 2.1b-2.1d and 2.2.

### 2.2 Poincare series, Kloosterman factors, signed Liouville reference (F.0-F.1, I.2, L.1, L.2, L.3)
* **NEW (L, no Lean)**: `F_ref = P[f_vac^{(a)} - f_vac^{(0)}] + 2 Lambda_a sqrt y int Theta_R g_sing(R) dR` as a `PSL(2,Z)`-invariant
  object; its non-vacuum spectral measure `mu_ref = nu_V + B_eff + sigma_err` on `Omega_0^Z`; the eight-term pairing identity
  `eq:L3`; the Kloosterman bounds `eq:L6`, `eq:L7`; dominance `eq:L11`, `eq:L12`, pointwise bound `eq:L16`, `|sigma_err|`
  elimination `eq:L17`, `eq:L18`.  Numerical constants (`e^{-0.80 a}`, `1.958`) are analytic.
* **Part A, run 7 (proved, axioms `[propext, Classical.choice, Quot.sound]`)**: generic `FormalResearch/NumberTheory/Kloosterman` (`kloo c m J` via `ZMod.stdAddChar` over `(ZMod c)^x`;
  `norm_kloo_le` `|S| <= c`, `kloo_add_mul_of_dvd` `c | N => S(m + N k, J; c) = S(m, J; c)`, same in `J`); `Spin/SpinZDensity` (`betaK`, `chiS` = `K_N^{(c)}(beta_k(b); u)`, `deltaC`,
  **`rhoC`** = `eq:L4` for `c : PNat`, **`norm_deltaC_le`** = `eq:F-common`, `norm_rhoC_le` crude bound `8 min(2, 8 pi^2 M E/c^2) e^{Z/c}/sqrt(E^2-J^2)` for every `c`);
  `SpinZDensityFactor` (**`rhoC_factor`** = `eq:L5`, `c | N`); `SpinZDensityL6` (**`norm_rhoC_le_L6`** = `eq:L6`, **`norm_rhoC_le_F10`** = `eq:F10`; `c <= 3`, `c | N`, `N >= 1`);
  `SpinZDensityF11` (**`rhoC_tail_two_le`** = `eq:F11` with the factor `M`, `summable_norm_rhoC`, `rhoTot = sum_c rhoC`); `SpinZDensityL7` (**`rhoC_tail_four_le`** = `eq:L7` with
  explicit `C_0 = 3200 pi^2/3`, `a >= 1`, `M >= 1`); `SpinZVirasoroD` (`Da`, `D0`, `rhoV` = `eq:L10`; `Da_le`, `Da_lower` (`c_6 = (1-e^{-1})^2/2`, `a >= 2`), `Da_gt_quad`,
  `rhoV_pos`, `rhoV_ge`: `rho_V >= D_a D_a/sqrt` when `max(t_L,t_R) >= 1`); `SpinZNarainIntervals` (`narain_intervals_disjoint`, first claim of `spinnotes:L2`(1)).
* **Part A, run 8 (proved, same axioms)**: `SpinZDensitySigma` (`rhoSigC`, `rhoSig`, `rhoSigTail`; **`rhoSigTail_le`** = `eq:F20` with the paper's constant, `0 <= m <= a/2`; **`rhoSigma_le`** = `spinnotes:L2`(1) third bullet); `SpinZNarainWeights` (`lamA`, `gNar`, `gSing` = `eq:L8`, `gSing_eq_of_mem` via `narain_intervals_disjoint`); `SpinZNarainFibre` (conventions `p_L = m/R + wR/2`, `t = p^2/2` of the wider-cone note; `rhoFib`, `hasDerivAt_Rplus`, **`rhoFib_J1_ge`** = `eq:L14`, **`rhoFib_J1_sing_ge`** = `eq:L15`, **`rhoFib_10_ge`**); `SpinZDominanceLow` (`NarainDominates`, `narain_floor_low`, **`rhoSigma_le_B_low`** = `eq:L12` complete, **`rhoGe2_le_low`** = `eq:L11` second line on `{Y <= gamma a}`).
* **Part A, run 9 (proved, same axioms)**: `SpinZDominanceC1` (**`rhoC_one_le`** = `eq:L11` first line, `c = 1`, all `E > |J|`, `a >= 100`; `rhoV_lower`, `rhoB_pos`), `SpinZDominanceSing` (`sing_absorb`), `SpinZDominanceHigh` (**`rhoGe2_le_high`** = `eq:L11` second line on `{Y > gamma a}`; `key_high`: `(rho_V + rho_B) r >= e^{Y/2+gamma a}/a^2`), `SpinZDominance` (**`spinZ_L11`**, **`spinZ_L11_L12`**: all `Y`, explicit `a_0 = 100`, constants `<= C_1 = 102400 pi^2/3`); the Narain measure: `SpinZNarainTheta` (**`thetaR_le`**, `Theta_R(i) <= 14(R+1/R)`), `SpinZNarainNorm` (**`integral_gNar`**, `int g = 1`), `SpinZNarainCSing` (**`CSingE_lt_top`**), `SpinZNarainMeasure` (`narainB`, `narainB_omega`, `narainB_atom_ge`, **`narainBeff_ge`**, **`thermal_le`**), `SpinZNarainDensity` (`narainBJ`, `fibre_le_narainBJ`, **`exists_narainDominates`**: `NarainDominates` discharged), `SpinZDominanceNarain` (**`spinZ_L11_L12_narain`**).  The explicit `a_0 = 100` comes from `4 pi sqrt(2a) <= 2 gamma a` (the `(1,0)` floor, `a >= 8 pi^2/gamma^2`), `E > 2` on `{Y > gamma a}` (`a >= 91`) and `(3/5) gamma a - (7/10) Y_R >= 51` (singular fibre), with `gamma > 9/10` (`gammaK_gt`).  The `(2/7,5/7)` AM-GM of the TeX is replaced by the equivalent threshold `s = e^{-kappa}`, `kappa = (3/2) Y_L - Y_R/2 - gamma a`.
  Open in Part A: `L.0b`(1), `L.3`, `eq:H15`, `eq:H18` (`eq:H13` is done, run 10, route 2.3e); absolute continuity of the energy marginals `narainBJ` of `B` (`rho_B dE = narainBJ` rather than `<=`; no bound uses it); assembling `mu_ref = nu_V + B_eff + sigma_err` as a positive measure on `Omega_0^Z` is Part B.
* Suggested route: prove the pairing directly on `L_odd` (finite sums of Hermite products) where `P[.]` reduces to a convergent
  explicit sum, then 2.1e.  Needs a Lean Poincare-series layer (first target: `c = 1` term and the `c >= 2` tail estimate `eq:L7`).

### 2.3 Slit-strip tip analysis (F.3, F.4, H.0-H.2)
* 2.3a `isl:F3`(1) `C_1(b_t, Delta)` identity `eq:F21`, strict monotonicity, `eq:F22`, `eq:F23`: **PARTLY DONE** (run 3: `SpinZSzC1Integrable` `szPhi_integrableOn`, `SpinZSzC1Mono` `szC1_mono` = `eq:F22`, `SpinZSzC1Tip` `szC1_le_tip` = `eq:F23`; open: strict monotonicity, limits, derivation of `eq:F21`) **(M-L)** (harmonic function on the
       slit strip `Omega_{b_t}`; Poisson formula; the integral formula `szC1` of `SpinZEnclosures` is the closed form used).
       Existing slit-strip Lean: `FormalResearch/ModularBootstrap/SlitStrip`, `StripBand`, `FoldTip` (spinless, same conformal map).
* 2.3b `isl:F3`(2) maximum principle (negative interior deficit, slit monotonicity), (3) analytic low-energy range: **NEW (M)**.
* 2.3c `isl:F4` weighted Poisson-Jensen: **EX** in part (`Spin/SpinS4_4_2_PJ`, `PoissonJensen`): check statement, else NEW (S-M).
* 2.3d `isl:H0` conformal coordinates `zeta_{b_t}`, Poisson integral `eq:H2`, multiplier family `eq:H3` and Cauchy bounds `eq:H4`: **DONE** (runs 4-5) except the two items below.
  Run 4: `PoissonJensen/HalfPlanePoisson` `halfPlane_poisson_repr`, `SpinZRhpPoisson` `rhp_poisson_folded`, `SpinZSlitChart` (`zetaB`, boundary correspondence), `SpinZEqH2` `eq_H2`
  (pull-backs `Re(Ghat o zeta)`), `SpinZMultiplierCauchy` (`eq:H4`).
  Run 5: `SpinZCsqrt` (principal root leaf lemmas); `SpinZChartBij` `zetaB_bijOn` (quarter strip onto the fourth quadrant, `psiB` the paper's inverse, conformal: `zetaB_deriv_ne_zero`);
  `SpinZChartSlit` (`slitStrip`, `zetaB_neg`, `zetaB_conj`, `zetaB_re_pos`); `SpinZChartCover` (`zetaB_surj` onto `Re zeta > 0`, `zetaB_fiber` = `{b, -b}`, `zetaB_deriv_ne_zero_of_ne`);
  `SpinZChartDescent` `exists_descent` (the descent `G = Ghat o zeta` of a bounded holomorphic even real-symmetric `G`; local inverses off `b = 0`, removable singularity at `zeta_{b_t}(0)`;
  this replaces the planned gluing by Schwarz reflection, which Mathlib does not have); `SpinZEqH2Slit` `eq_H2_slit` (`eq:H2` for every such `G` whose descent is continuous up to
  `Re zeta = 0`) with `eq_H2_slit_value'` (`h_slit(v) = lim Re G(x(v) + i eps)`) and `eq_H2_edge_value` (`h_edge(s) = lim Re G(u(s) + i(1/2 - eps))`);
  `SpinZMultiplierFamily` (`phi3`, `polyG` = `g_r` of `eq:H3`: bounded, holomorphic on `Re zeta >= 0` neighbourhoods, real on `zeta >= 0`, order 3 at `0`; `multSymbol_cauchy` = `eq:H4` for the family).
  **OPEN (M):** (i) `eq:H2` for log-growth boundary data (the `U_orig` of `eq:K-aux`: `12 L_Delta(x(v)) ~ log 1/(1-v)` on the slit; `hardy_integral_zero` allows polynomial growth with `L^1`
  boundary values) and a Lean definition of `U_orig^{(b)}`; (ii) `eq:H2` for a bounded harmonic `h` that is not `Re` of a bounded holomorphic function (the conjugate need not be bounded;
  the holomorphic route covers `H^{(8)}_{Phi,j}`, `P(e^{-F_*}; zeta)` and `F_*`, which is what the paper applies).
* 2.3e `isl:H1` Bromwich representation `eq:H8`-`eq:H9`, exact algebraic identities `eq:H10`-`eq:H11`, uniform strip-edge bound `eq:H13`,
       `eq:H15`, slit `L^1` bound `eq:H18`: **PARTLY DONE** (run 6; `eq:H13` run 10, its `N`-step form run 11).  Done: the chiral Laplace identity (`SpinZChiralLaplace` `integral_chiC_sq_gaussian`), the chiral Bromwich
       identity `eq:H20` (`SpinZBromwichChiral` `bromwich_chiral`, by Fourier inversion; `chiC` = `C_1(A,t) = cos(4 pi sqrt(A t))`), `eq:H8` for every summable coefficient sequence
       (`SpinZBromwichSeries` `bromwich_series_N`, `N : ℕ`: `pi sqrt(2t) (1/(2 pi i)) int z^{-1/2} e^{2 pi t z - 2 pi S/z} M(q)(1-e^{-2 pi N/z}) dz = sum_n m_n (C_1(S+n,t) - C_1(S+n+N,t))`;
       `bromwich_series` is `N = 1`, i.e. `(1-q)` and `C_1(S+n,t) - C_1(S+n+1,t)`, `S = 2 a w^2 + k`; dominated by the `n`-uniform bound `|I_n| <= K (1+|y|)^{-3/2}`), the kernel shift bound `eq:F9` (`SpinZChiralKernel` `norm_chiC_sub_le`).  **DONE (run 7)**: `eq:H9` (`Spin/SpinZBromwichSubtract`, `bromwich_subtracted_N` for `N : ℕ`, with `bromwich_subtracted` its `N = 1` case, for every `t > 0`: the paper's "small `t_L`" restriction is not needed, since `|e^{2 pi t z}| = e^{2 pi t c}` on the line; proof by `bromwich_series_N` minus the zero-mean contour lemma `SpinZBromwichZeroMean` `integral_bromG_line_eq_zero`, Cauchy on `[c,X] x [-X,X]`). `eq:H10` (`Spin/SpinZBromwichAlgebra`: `eqH10_re`, `eqH10_cancel_of_sq`). **DONE (run 8):** `eq:H11` (`Spin/SpinZBromwichH11`, `eqH11`: the exact strip-edge identity with the paper's `rho`, `rtilde`, `theta`, `theta_*`, `R_L^2` unfolded; reduces to `eqH10_re`, `eqH10_cancel_of_sq` and `sin_sq_arctan_sub_arctan`, which gives the `(v sin theta + p cos theta)^2 = R^2 sin^2(theta - theta*)` step). **DONE (run 10):** `eq:H13` (cases A and B; `Spin/SpinZH13Integrals`, `SpinZH13Core`, `SpinZH13Setup`, `SpinZH13Line`, `SpinZEqH13`): **`eqH13`**
       (`|K_1^{(M,k)}(b_L; 2t)| <= C sqrt(a)(1+u^3) log(2+a) min(1,2t) exp(2 pi sqrt(2 a t) + a E_raw)`, `C` depending only on `W_max >= sum_r |g_r|`, for
       `a >= 1`, `u >= 0`, `Delta in [0, 2/25]`, `b_L = p + i v`, every `k >= 0`, every `t > 0`, with `E_raw` of `isl:eq-H12` formalised as an `sSup` (`eRaw`); the polynomial symbol is
       general (`symbolP K g`, `g` = the symbol at the fixed strip-edge point), `eqH13_family` specialises to the family `isl:eq-H3`).  Proof: `bromwich_series`/`bromwich_subtracted` + the pointwise
       bound `norm_integrand_A_le`/`_B_le` + `eqH11`/`eqH10_re` (`phiA_eq_mem`: the exponent is `a x` for an element `x` of the `E_raw` set) + the real cores `coreA`, `coreB` (split at
       `rho = R_cut`, crude power-law integral `integral_min_rpow`, outer decay, inner Gaussian).  Differences from the TeX: no `t_L >= 1` in Case A (holds for every `t`), the sharper
       `sqrt(log)` of Case A(ii) is not used (the stated `log(2+a)` absorbs it), `v_L >= 2/5` (not `0.41`) and `p_L <= u + 1/2` are derived (`bL_bounds`).  **OPEN:** `eq:H15`, `eq:H18`.
       `eq:H15` is stated for the `(N,mu)`-step `F^{(M,k)}_{Phi,j}` (`6 | N`, factor `N^2 mu`): it needs (i) the series-level Bromwich identities with `1 - e^{-2 pi N/z}`
       (done: `bromwich_series_N`, `bromwich_subtracted_N`, with the bound `|1 - e^{-2 pi N/z}| <= min(2, 2 pi N/|z|)` of `SpinZBromwichExpBound`; **`eq:H13` for the `N`-step kernel is done (run 11)**: `eqH13_N` with `K1M_N` and the prefactor `C N` (`norm_one_sub_cexp_neg_le_mul`: `|1 - e^{-2 pi N/z}| <= N min(2, 2 pi/|z|)`, so the exponential rates are unchanged and only the prefactor gains `N`; `eqH13` is its `N = 1` case) and (ii) the multiplied density
       `rho^{(M,k)} = sum_n m_n rho^{(8,N,mu)}_{j+k+n}` and its `c = 1` / `c >= 2` split against `rho_V + rho_B` (`rhoV_ge`, `rhoFib_10_ge`, `spinZ_L11`, Cauchy at `rho = 1 + 1/a`:
       `multCoeff_cauchy`), (iii) `M[Phi]` as a measure integral: `nu_V` is only a density (`rhoV`) in Lean, and (iv) the identification of `F^{(M,k)}_{Phi,j}` (built from `h8F`)
       with the density pairing `eq:H6`/`eq:L3` (Part B).  `eq:H18` additionally needs `eq:F29` (not in Lean) and `psi_slit`/`S_slit` (`multSymbol_cauchy`).
       `sup_m |H^{(8)}_{Phi,m}(b)| < infinity` for fixed `b` follows from `eq:H15` at `k = 0` (not yet) and is open.* 2.3f `isl:H2`(1) `F_*(b) = 2 arcsin(sinh(pi b))/b`, `Re F_* > 0`, `d_0 = 4.3552...` (`eq:H26`), dual lower bound `eq:H27`: **NEW (M)**
       (`d_0` identity: `szD0 = (4/pi) int ds/x(s;xi_*)^2 - 4 sqrt 2/xi_*`, and `szF12(kappa_*,0) = 0`, `d/dDelta szF12 = d_0` at `0+`).
* 2.3g `isl:H2`(2) multiplier inversion `eq:H28`: **DONE** for the abstract part (run 5): `SpinZMultiplierInverse` `multCoeff_convolution` (`M^{-1} M = 1`, coefficient form, for every entire symbol) and
  `multiplier_inversion_exp`/`SpinZSeriesInversion` `multiplier_inversion` (Fubini: `sum_k m^{(-1)}_k (sum_n m_n H_{k+n}) = H_0` for summable `m, m^{(-1)}` and bounded `H`).  Run 6: uniform summability from `eq:H4` at `rho = 2`
  (`SpinZMultiplierSummable`: `|m_n|, |m_n^{(-1)}| <= C 2^{-n}` with `C = exp(a sum_r W_r 2^r)` on all of `Re zeta >= 0`, `summable_multCoeff`/`_Inv`, `tsum_norm_multCoeff_le`; and
  `multSymbol_inversion`: `eq:H28` for the family and every bounded `H`).  **OPEN:** `sup_m |H^{(8)}_{Phi,m}| < infinity` (from 2.3e), the only input of `eq:H28` left.

### 2.4 Multipliers and certified margins (Part K)
* `spinnotes:K1` (Wiener multiplier `M_4 = exp(a Delta P_4)`, `|w| < 1`, `eq:K11`-`eq:K17`): **NEW (M-L)**, uses `Re e_a > 0` = `k1_pos` (**ENC**).
  The exact identities `eq:K16`-`eq:K17` are **DONE** (run 2; `Spin/SpinZP4Identities`: `P4Data.P_sub_h_eq_K16`, `_K17`, the `q = q_* U` form
  used in `spinnotes:K4`, `hasDerivAt_P_qs`).
* `spinnotes:K2` (polynomial multipliers `P_{K,0}`, tip vanishing of order 2): **NEW (M)**.
* `f_{kappa_*}(0) = 0` **DONE** (run 2; `Spin/SpinZTipZero`: `szF12_kappaStar_zero`).  The `d_0` identity (run-4 analysis of its two halves: **(A)** the explicit
  right derivative `d/dDelta szF12(kappa_*, .)|_{0+} = -4 sqrt 2/xi_* + (4/pi) int_0^infty ds/X(s)^2`, `X(s) = arsinh(cosh s)/pi`, is elementary: `12 szC1 = (16/pi) log sinh(pi b_t) + (8/pi) int (1 - X/sqrt(X^2+Delta))`,
  `b_t^2 = xi_*^2 - Delta/2`, `coth(pi xi_*) = sqrt 2`, the integrand vanishes at `Delta = 0` for every `b_t` and `0 <= (1 - X/sqrt(X^2+Delta))/Delta <= 1/(2X^2)` dominated by `szX_ge`; **DONE** (`Spin/SpinZTipDeriv`: `hasDerivWithinAt_szF12_kappaStar_zero`; the moving `b_t` needs no derivative bound: for `Delta` in `(0, xi_*^2]`, `b_t >= xi_*/sqrt 2` gives a `Delta`-free majorant `1/(2 X_{b0}^2)`);
  (B) needs only `eq_H2_slit` (`SpinZEqH2Slit`) applied to `F_* - pi/xi_*` bounded with descent continuous up to `Re zeta = 0`, not the log-growth extension of 2.3d (i) **DONE** (`Spin/SpinZFStar{,Descent,Boundary,TipLimit}`, `Spin/SpinZD0Identity`: `szD0_eq`, `hasDerivWithinAt_szF12_kappaStar_zero_szD0`; `F_* -> +-2 pi i` as `zeta -> -+i`, only `Re F_* -> 0`; the slit substitution is `v = sinh s/sqrt(1+cosh^2 s)`);
  **(B)** `(4/pi) int ds/X^2 - 4 sqrt 2/xi_* = szD0` needs `F_*` holomorphic on `Omega_{xi_*}` with the stated boundary values, `eq:H2` for `Re F_* - pi/xi_*`, the tip expansion `F_* - pi/xi_* = -(2 sqrt 2/xi_*) zeta + O(zeta^2)`, and integration by parts; **NEW (L)**, after 2.3d (i))  -- statement as before: (`szD0 = d/dDelta szF12` at `0+`,
  i.e. `(2/pi) int r_*(u_0(s)) ds = (4/pi) int ds/x(s;xi_*)^2 - 4 sqrt 2/xi_*`) is **not** a rational identity: it is the `xi -> 0+` limit of the Poisson
  formula `eq:H2` for `Re F_* - pi/xi_*` (step 2.3f/2.3d), so it moves to runs 3-4 with the slit-strip analysis.
* `spinnotes:K4`(1) small-`Delta`: **ENC** `k1_edge` (`D_e < 3.73`), `k1_slit` (`D_s < 10.94`), with `k4a_quad`:
  `12 C_1^{new} <= -c_{1,P4} Delta^2`, `c_{1,P4} > 40` (**NEW (S)** from the three fields + `d_0` identity 2.3f; slit
  `T_{A,Delta}` majorant => `S_slit^* - Delta Re h_4` harmonic subtraction **NEW (M)** by `eq:K5`).
* `spinnotes:K4`(2): **ENC** `k2_slit`, `k2_edge`, `k2_wiener` => `12 C_1^{eff} <= -4.2 Delta^2 <= -1.05e-8` (**NEW (S)**).
* `spinnotes:K4`(3): **ENC** `k3_cover`.
* `spinnotes:K4a`: **ENC** `k4a_quad`, `k4a_far`.
* Section K "auxiliary measure" `eq:K-aux1`-`eq:K-aux`: analytic part **DONE** (run 3; `Spin/SpinZAuxTangent` `slitX_sub_ge`, `aux_tangent_bound`;
  `SpinZAuxPoisson` `auxPoissonG_eq_integral`, `auxPoissonG_endpoint_min` for `Q = d0 + d2 v^2`; `SpinZAuxIntegrable`; `SpinZAuxMargin`
  `aux_margin_plus/minus`: `2 pi e + 2 gamma + 1/20 < I` from `SpinZAuxEnclosure`).  Remaining: the folded Poisson formula identifying `I` with
  `-12 U_orig` (part of 2.3d/`eq:H2`); the 16 endpoint inequalities `eq:K-aux3`
  are **ENC-extra** `SpinZAuxEnclosure` (not in the PLAN list; owner to confirm).
* `K4_LEAN_PATH.md` (QIprojects `CFT/modular_bootstrap/notes`): Lean-friendly replacements for the certificates (exact-rational `P_4`
  edge `D_e < 4.759`, seven-box cover with `f'' < -111`); a field discharged by one of them is stated with its constants.

### 2.5 Exclusion and the Airy coefficient (L.3a - L.8)
* `spinnotes:L3a` variable-radius tip averaging `eq:L-tip-average`, `eq:L-scaled-tip`: **NEW (L)** (circle argument at radii
  `3/2` with `Delta h`, inversion cost `O(Delta|zeta|^2)`; inputs K.1, K.2, K.4(1)-(2), K.4a).
* `spinnotes:L4` no feasible `Phi in Abar` with `Phi_vac >= 0`, `M[Phi] > 0` below `T = kappa_* a - C a^{1/3}(log a)^{2/3}`
  (hence `Delta >= n/Lambda_V - C n^{1/3} (log n)^{2/3}`): **NEW (L)**; positivity `T_{Abar}(Omega_0^Z) > 0` for `c >= c_0`
  (needed for 1.2/1.4) follows from this and is the first usable consequence.
* `spinnotes:L5` (adjoint shift ratio, band negativity, gap mass `eq:L27`, `eq:L28`), `L6` (box localisation
  `|j| <= C a^{2/3}(log a)^{1/3}`), `L7` (critical-slit multiplier and Airy potential `eq:L34`): **NEW (L)**.
* `spinnotes:L8` (`eq:L38`): Airy transfer.  Recalled Airy inputs: `ap:thmQ`(4), `lam:thmB` are **EX**; `ap:lemHp` (Lemma H') is **EX** at `s = 0` (`Special/AiryCftLemHp.airy_lemHp_class`)
  (`airy_sign_equality_iff`; at `u_1 = a_1` the equality `g = -C Ai^2/(u - a_1)`).  Remaining **NEW (M)**: the entire limit of the
  summed original rows and the unfolded Hardy bound => `u_1 <= a_1 + o(1)`.
* `spinnotes:L8a` rigidity at the sharp cutoff (tapered sum `-> G_Ai/(2 A_*)`, `G_Ai = -Ai^2/(u - a_1)`, `|j| = o(a^{2/3})`, TV limits
  of signed/absolute energy marginals): **NEW (L)** after L.8; `lam:thmB` equality case is EX.
* `spinnotes:L9` exact symbolic identities: scripts `verify_spinning_integer_liouville.py`; the algebraic identities are **NEW (S)**
  as needed per step (`ring`/`field_simp`); the "log consistency" part is bookkeeping, not mathematics.

## 3. `isl:finite` (given `isl:main`)

(a) 1.6 + `isl:main` at `eta = 1/2`, `C = B`.  (b) Cayley change of variables `varpi = (beta - 1)/(beta + 1)`, finite-order
functionals = finite combinations of `psi_m(4 pi t_L) psi_n(4 pi t_R)`, `m + n` odd, `m + n <= P`: **NEW (M)**; EX: `spinDLPi`
(Laguerre/Taylor correspondence, `sd:LP`(i)), `spin_tensor_cayley_*`, `spin_lagL_add`.  (c) `lim_P Delta_P^{opt} = Delta_best^B(Omega_0^Z)`:
`spinDLPii` (`sd:LP`(ii)) EX + `isl:main` positivity.

## 4. Recommended order for later runs

Run 3 (**done**): dedup, K-aux analytic part, `szC1` finiteness/`eq:F22`/`eq:F23`.  Run 4 (**done**): `eq:H2` for pull-backs, chart boundary correspondence, `eq:H4`.
Run 5 (**done**): bijectivity/covering/descent of `zeta_{b_t}`, `eq:H2` for every bounded even real-symmetric holomorphic `G`, `eq:H3` family, `M^{-1} M = 1`, `eq:H28` Fubini step.
Run 6 (**done**): `eq:H28` summability and inversion for the family, `eq:F9`, the chiral Laplace and Bromwich identities, `eq:H8`; design note `SPINZ_POINCARE_DESIGN.md` for 2.2.
Run 11 (**done**): the `N`-step `eq:H13` (`eqH13_N`, `eqH13_family_N`; route 2.3e), with `eqH13`, `eqH13_family`, `K1M_le_A`, `K1M_le_B` re-derived as the `N = 1` cases.
Run 10 (**partly done**): `eq:H13` (cases A and B, route 2.3e).  `eq:H15`, `eq:H18`, `L.0b`(1) were analysed and not started: see 2.3e and 2.1c for the missing infrastructure (`N`-step series Bromwich identities, `nu_V` as a measure, `eq:F29`, the Part B pairing).
Run 7 onward: **Part A of the design note first** (Kloosterman definition, the explicit densities `rho^{(c)}`, `nu_V`, `B_eff`, all bounds `eq:F10`-`eq:L12`; no modular group needed), with `2.1b`, `2.1d`
(independent of 2.2) and `eq:H9`, `eq:H13` (done, run 10); then `eq:H15`, `eq:H18`, `2.1c`, then 2.4 (`K1`, `K2`); Part B (Poincare identification, pairing `eq:L3`) last.  `d_0` (A), (B) and `isl:finite`(b), (c) are
independent of the lower bound and can fill gaps.

## 5. Steps that gate `SpinZLowerBound` (critical path, state after run 5)

`SpinZLowerBound` needs (TeX: `spinning_integer_liouville.tex` L.8 uses L.0a, L.0b, H1(1)-(2), K1-K2, K4, K4a, `eq:H28`, `eq:H26`):
1. **2.2 Poincare series, Kloosterman bounds, signed Liouville reference** (`F.0`-`F.1`, `I.2`, `L.1`-`L.3`): no Lean, the largest block.  Run-6 design (`SPINZ_POINCARE_DESIGN.md`): split into
   Part A (explicit densities and estimates, no modular group; gates 2.1c, `eq:H13`/`H15`/`H18`, `L.3`) and Part B (identification of the densities as the spectral coefficients of `F_ref`, the
   pairing `eq:L3`; gates only 2.1e and `eq:L13`).  2.1b and 2.1d do **not** depend on 2.2.
2. **2.1b-2.1e** `L_odd` density, lattice trace `M[Phi] <= C_a M_2[Phi]`, strip holomorphy of the 8-point differences, Poincare/signed-reference pairing on `Abar` (after 2.2).
3. **2.3e** Bromwich: `eq:H8` done (run 6), `eq:H9`-`eq:H11` done (runs 7-8), `eq:H13` done (run 10); open `eq:H15`, `eq:H18`, giving `sup_m |H^{(8)}_{Phi,m}| < infinity` and the slit `L^1` bound (the inputs of `eq:H28` and of every `eq:K` estimate).
4. **2.4** `spinnotes:K1` (Wiener multiplier `M_4`, `eq:K11`-`eq:K17`), `K2` (polynomial multipliers), `K4`(1) assembled from the enclosure fields.  The **`d_0` identity**
   `szD0 = d/dDelta szF12 |_{0+}` is consumed by no enclosure field (`k4a_quad` is a statement about `iteratedDeriv 2 (szF12 kappaStar)`); the paper's K.4(1) assembly cancels the linear tip term
   with `d_0` (`eq:H26`), so it is needed iff the assembly of `12 C_1^new <= -c Delta^2` from the fields is formalised as written (decide at that step; sub-steps (A) elementary, (B) after `eq:H2` for `F_*`,
   for which `eq_H2_slit` now gives the holomorphic form once `F_*` is shown bounded holomorphic even on `Omega_{xi_*}`).  The `eq:K-aux` identification of `I` with `-12 U_orig` needs open item (i) of 2.3d.
5. **2.5** `L.3a`, `L.4`, `L.5`-`L.7`, `L.8`, `L.8a`.
Done and not gating further: 1.1-1.6, K-aux analytic part, `eq:H2`/`eq:H3`/`eq:H4`/`M^{-1} M = 1`/`eq:H28` Fubini step and summability, `eq:F9`, `eq:H8`/`eq:H20`, `eq:F22`, `eq:F23`, `f_{kappa_*}(0) = 0`.

1. Run 2 (**done**): 1.5, 1.6, the `P_4` rational identities, `f(0) = 0`.  Left over from run 2's list: the analytic part of K-aux
   (`x(v) - b >= v^2/(2 pi)`, tangent-line bound, endpoint-minimum principle; S-M) and the `d_0` identity (moved to step 2).
   `K4_LEAN_PATH` replacements as concrete certificates are *not* planned yet (owner decision).
2. Runs 3-4: 2.3a-2.3g (slit-strip tip coefficient and Bromwich estimates, with the `d_0` identity), reusing `SlitStrip`/`StripBand`;
   also `isl:finite`(b) (Cayley change of variables) and (c) (`spinDLPii`), which are independent of the lower bound's proof.
3. Runs 5-7: 2.2 (Poincare/Kloosterman layer, `L_odd` pairing), 2.1b-2.1e.
4. Runs 8-10: 2.5 (L.3a, L.4, L.5-L.7, L.8, L.8a).
