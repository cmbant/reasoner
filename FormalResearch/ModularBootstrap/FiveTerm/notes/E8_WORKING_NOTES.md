# FIVE-U E8 / E8vi plan (worktree reasoner-fiveu-e4ibp, branch lean-fiveu-e8, files FiveTerm/UpperE8*.lean)

Objects: Wtip P c d = airyWindowProd 1 (a_1 - d) (uSite P0 c) (epsU P c); Pi0 P c n = Re Wtip(a_n;0)/Ai'(a_n)^2.
Sites: u_k = a_k (k<=N), -kappa sigmaHat(chiTilde k) (N<k<=2N), uWKB k (k>2N); eps_u,k = kappa sigmaHat'(chiTilde k) epsPrime_k (2<=k<=2N), 0 beyond.
NB eps_k = 0 for k>2N (so Paper I `*_real_pos` lemmas with hypothesis eps_k /= 0 do not apply directly: nonneg versions needed).

| clause | Paper I / tree input | what must be new | est. lines | status |
|---|---|---|---|---|
| tail hyp (AiryProdTailHypothesis for any P,c) | Product.lean `AiryProdTailHypothesis`, `deltaWKB_le_exists` | finiteness of {k<=2N}: constant = finite max | 80 | planned (UpperE8Pos) |
| (iii-sign) Pi0 >= 0 (n>=2) | `airyWindowProd_at_airyZero_gt`, `hasProd_airyProdTailExcept`, `airyProdFactor_ofReal` | tail-except at real point is real >= 0 (closed set argument, eps may vanish) | 200 | planned (UpperE8Pos) |
| E8vi | `airyWindowProd_at_airyZero_le` (f=1,n=1): Wtip(a_1)=-(Ai')^2 d R_1; E1 (`e1`, `tilde_derivs`, `S_sizes`-type) | R_1 real >0, |R_1-1|<=C(lam+c^-1 log c): sites shift sum O(1/c) (N<k<=2N via Sfun = theta lam s_Ai+(1-theta)R, sigmaHat_site_error; k>2N deltaWKB), eps_u^2<=C lam via sigmaHat'=t1/lam<=B/lam, chiSh-xi*<=5/2 epsA, eta^2<=C lam k^(2/3) | 700-1000 | planned (UpperE8vi*) |
| (i) envelope | `airyWindowProd_bound` (Lemma G) | UNIFORM constant in (c,d,P): needs explicit dependence of `airyProdTail_norm_le_of_avoid` on the hypothesis constant (Paper I only gives existential C), plus site error / eps bounds from E1 | 600+ | open |
| (ii) vac integral | `lemma_G_integrable`, Lemma V/E, `ap:thmD` quadrature | integrability uniform, sum of Pi_n(0), O(c^-7/3) | 1500+ | open |
| (iii) Pin-asymp | Lemma V, `tail_log_error_bound`, `window_tail_cauchy_log_bound` | per-cell Airy asymptotics with taper | 2000+ | open |
| sum n<=n0 Pi_n(0) <= C' c^-1/3 delta | Lemma V | ... | 500 | open |
| (iv) Wtip-local | `Quadrature.lean`, `lemma_G_circle_ratio` | good radius R_N, finite disc quadrature | 1500+ | open |
| (v) tail beyond sigma_split | `Tail*.lean` | | 1500+ | open |


# STATUS (end of run 2)
Proved + guarded, `lake build` OK per module, branch lean-fiveu-e8 (not pushed). Clauses of `E8` (verbatim as `E8Cl1..E8Cl7` in `UpperE8Shell`):
- (i) `e8i`/`e8cl1`; (iii-sign) `e8cl3` (`pi0_nonneg`); (ii) vacuum integral `e8cl2 : UniformEstBuf E8Cl2` (`UpperE8Cl2`);
  (ii) low cells `e8cl4 : UniformEstBuf E8Cl4` (`UpperE8Cl4`).  `e8_of_clauses` (`UpperE8Shell`) assembles `E8` from `E8Cl1..E8Cl7`
  (monotonicity in `(C, C')` proved for Cl1,2,3,4,6,7; for Cl5 (cell asymptotics) it is the hypothesis `h5mono`, which needs `coshm1 >= 0` on `n_0 < n <= 2N`).
- Infrastructure: `UpperE8Exc` (`airyProdTailExcept_le_unif`: tail omitting `n` at `a_n` is `<= C(C_H)`), `UpperE8Vac` (`wtip_at_zero`,
  `wtip_quadrature`, `vac_decomp`: exact Lemma V for the tapered sites), `UpperE8VacB` (`pi0_le`, `pi0_div_sum`, `pi0_tail_sum`), `UpperE8vi` (`x1_close`),
  `UpperE8Site` (`site_data3`: adds `eps_u^2 <= C eta_k^2 k^{-2/3}`), `UpperE8Eps` (`eps_eta_bound`).
- (iv) groundwork: `UpperE8Defect` (`airy_defect_ball_int`: Theorem D with an angular-integral bound), `UpperE8Radius` (`radius_cell`, `good_circle_N`:
  `R_N` with `N^{-1/3}/3` clearance, `CftCircleData`, `|Ai|^2 >= (25 pi)^{-1}(1+R)^{-1/2} e`, `||R_+-||e <= 30 sqrt pi`), `UpperE8Local`
  (`wtip_local_of_circle`: `E8Cl6`'s quadrature bound `<= (R/2) 30 sqrt(pi) M (I_+ + I_-)` from the angular integrals `I_+-` of `G = ||W - f_*||/e`).

# STATUS (end of run 3): (iv) DONE
`e8cl6 : UniformEstBuf E8Cl6` proved + guarded (`UpperE8Cl6`), via `circle_main` (`UpperE8Circ3`).  New modules (all built):
`UpperE8Arc` (complex `norm_prod_sub_one_le`, `airyProdTail_sub_one_le`, `arc_integral`, `circle_dist_sq`, `factor_sub_one_norm`),
`UpperE8Sums` (node sums, `sum_weighted`, `sum_tail_four_thirds`), `UpperE8Dist` (`dist_lower`: `A_k >= N^{-1/3}(1+|k-N|)/6`, `dist_tail`),
`UpperE8Circ1` (`CircHyp`, `factor_bound`, `tail_sub_one_le`), `UpperE8Circ2` (`Sb_le`, `Sb_integral`), `UpperE8Circ3` (`G_le`, `circle_main`),
`UpperE8Cl6` (`lam_le_Kl`, `d_le_Ninv`, `e8cl6`).  Remaining clauses of `E8`: `E8Cl5` (iii) and `E8Cl7` (v); `e8_of_clauses` needs
`h5mono` (monotonicity of Cl5 in (C,C'), i.e. `coshm1 >= 0`).

# STATUS (end of run 4): (v) DONE; (iii) planned below
`e8cl7 : UniformEstBuf E8Cl7` proved + guarded (`UpperE8Cl7`), all modules built (`lake build ...UpperE8Cl7`), committed on `lean-fiveu-e8`.
Route as in V1-V5, with two simplifications found on the way: (a) the radius needs NOT be re-derived: `E8Cl6` already gives `R` with
`|a_N| < R < |a_{N+1}|`, and `zero_geom` (gap bound `a_N - a_{N+1} <= 2.05 N^{-1/3}`, `airyCft_abs_sq_ge`) gives `R - |a_N| <= 3 N^{-1/3}`,
`|a_N| >= N^{2/3}`; (b) `kappa*sigmaHat(xsplit) = |a_N|` EXACTLY (`kappa_sigma_split`: `mid_point` at `k = N`, theta = 1), so no V4 radius mismatch.
Modules (all <= 250 lines, imported in the umbrella after `UpperE8FTail`):
* `UpperE8TailInt`: `exp_tail`/`tail_pos` (`|int_{Ioi R} g| <= K R^{-2}` if `|g| <= K e` on `[R, inf)`, `R >= 10`), `fAiry_env`
  (`||f_*(u)|| <= C (1+|u|)^{-3/2} e(u)`), `fAiry_integral_zero` (`int f_* = 0` via `airy_quadrature`), `fAiry_pos_le`, `fAiry_neg_tail`;
* `UpperE8TailRed`: `split_three`, `re_local`, `neg_tail_red` (abstract in `W`: `int_{Iic(-R)} Re W = sum'_m Re W(a_{N+1+m})/Ai'^2 + int_R^inf Ai(-t)^2/(t-|a_1|) dt`
  up to `E + (K+9) R^{-2}`, from quadrature + local defect with `A = 1`);
* `UpperE8TailGeom`: `rpow_neg_sub` (MVT for `x^{-p}`), `zero_geom`, `geom_err`;
* `UpperE8Cl7A`: `tail_change_of_var`, `power_scale`, `cl7_analytic` (needs `32 <= N`, `kappa sigma_s = |a_N|`, `E8Cl1`, `E8Cl6`);
* `UpperE8Cl7B`: `cl7_sums` (`Re W(a_n;d)/Ai'^2 = Pi0 n (1 - d/(a_1-a_n))`, nonnegativity, `vac_decomp` summability);
* `UpperE8Cl7`: `UniformEstBuf.bind` (uses an `UniformEstBuf` estimate `S` as hypothesis of another, constants `(C, C')` shared; used with
  `S = E8Cl6 /\ E8Cl1`), `kappa_sigma_split`, `N_rpow_le`, `e8cl7`.
Shell change: `h5mono` of `e8_of_clauses` is NOT provable for all `c >= 1` (needs `coshm1 >= 0`, true only for `c` large by `E1`): replaced by
`E8Cl5Pos P c := forall n0 < n <= 2N, 0 <= coshm1 P c n`, `E8Cl5P := E8Cl5 /\ E8Cl5Pos` with `E8Cl5P_mono` PROVED (needs only `c >= 1`),
and `e8_of_clauses` takes `h5 : UniformEstBuf E8Cl5P` (projects back to `E8` by `UniformEstBuf.imp`).  So `h5mono` is no longer an issue:
step C5.0 below proves the `E8Cl5Pos` part from `e1`.  (The module docstring of `UpperE8Shell` still mentions the old `h5mono` wording.)

# PLAN for (iii) = `E8Cl5` (clause `cts:Pin-asymp`); target: `e8cl5 : UniformEstBuf E8Cl5P`
Statement: for `n0 < n <= 2N`: `|Pi0 n - M_n| <= C rel_n M_n + [N<n] C n^{-10/3}`, `M_n = (Ai'(a_n)^{-2})^2 coshm1_n / (2 pi^2 (|a_n|-|a_1|))`,
`rel_n = n^{-2} + lam n^{-1/3} + c^{-1} log c + [n <= 2 n0] lam + [N<n]/(2N-n+1)`.
Mathematics (TeX `constant_term_slit_strip.tex` lines 1070-1099, proof of Lemma C13 (2)).  `Pi0 n = Q_n T_n / g_n` exactly (`wtip_at_zero`, `pi0_le`), `g_n = a_1 - a_n = |a_n|-|a_1|`,
`Q_n = (a_n-u_n)^2 + eps_n^2`, `T_n = airyProdTailExcept 1 n .. (a_n) = prod_{k>=2, k != n} F_k`, `F_k = ((a_n-u_k)^2+eps_k^2)/(a_n-a_k)^2`.
For `k <= N`: `u_k = a_k`, `F_k = 1 + eps_k^2/(a_n-a_k)^2`.  Euler: `eps_n^2 prod_{m != 0} (1+eta^2/m^2) = (v'(n))^2 (cosh 2 pi eta - 1)/(2 pi^2)` when
`eps_n = v'(n) eta`, `v'(n) = 1/Ai'(a_n)^2` (= the spacing of the sites), since `sinh^2(pi eta)/(pi^2 eta^2) = prod (1+eta^2/m^2)`.
So `Q_n T_n ~ (Ai'^{-2})^2 coshm1_n/(2 pi^2)` and `Pi0 n = Q_n T_n/g_n ~ M_n`.  The steps below are a rigorous version with the stated errors.

Steps (each a new leaf module <= 500 lines; names `UpperE8C5*`):
* C5.0 `UpperE8C5Pos` DONE (`e8cl5pos : UniformEstBuf (fun _ _ _ P c _ => E8Cl5Pos P c)`, built, guarded; uses `R.n0min := max _ 2` since `n0 < n` allows `n = 1`): `E8Cl5Pos P c` for `c` large, uniformly: `e1` (`UpperE1Final`, clause `0 < coshm1 P c k` for all `k >= 2`, with `c_1(P)`)
  turned into `UniformEstBuf (fun _ _ _ P c _ => E8Cl5Pos P c)` by the `UniformEstBuf.imp`/`UniformEst.of_forall` pattern (take `c0 := c_1` after `P`; `D` irrelevant).
  Sources: `n0 < k <= N`: `e1MiddleBand` (proved; `UpperE1MidBand`); `N < k <= 2N`: `heights_high` (`UpperE1Height`).  First check the quantifier order of `E1`
  (`UpperEstimates` line ~229) against `UniformEstBuf`.
* C5.1 `UpperE8C5Alg` (~350): exact algebra.  For `n >= 2`: `T_n = exp (sum' log F_k)` with `F_k > 0` (`airyProdTailExcept_real_nonneg` gives `T_n >= 0`; each factor positive since
  `a_n != a_k`; `hasProd_airyProdTailExcept` -> log via `HasProd`/`Real.exp_tsum`; mimic the real product `p m` set-up of `UpperE8Exc.airyProdTailExcept_le_unif`).
  Split `log T_n = A_n + B_n + D_n`: `A_n = sum_{2<=k<=N, k != n} log(1+eps_k^2/(a_n-a_k)^2)` (comb part), `B_n =` the taper `N<k<=2N`, `D_n =` the tail `k > 2N`
  (`eps = 0`, `u_k = uWKB`, `|log F_k| <= C |delta_k|/|a_n-a_k|` with `|delta_k| <= C0 k^{-4/3}`, summing to `O(c^{-1} log c)` for `n <= N` exactly as in the TeX bound;
  reuse `UpperE8Dist`, `UpperE8Sums` (`sum_weighted`, `sum_tail_four_thirds`); the real-point separations are `airyZero_separation`, `airyZero_abs_sub_ge`).
  Displacement part: `|log F_k - log(1+eps_k^2/(a_n-a_k)^2)| <= 2|delta_k|/|a_n-a_k| + delta_k^2/(a_n-a_k)^2` via `UpperPairPhi.log_one_add_sub_le` (`|log(1+e)-e| <= 2e^2`).
* C5.2 `UpperE8C5Scale` (~450): the regular interpolations at real index `a >= 1` needed by `pair_drift` (`UpperPairDrift`; `ScaleHyp`, `WeightHyp` of `UpperPairTaylor`).
  Scale: for `a <= 2N` the site curve `a -> -u(a) = kappa sigmaHat(chiTilde a)`: `ScaleHyp` from `UpperE6Scale.chiTilde_scaleHyp` (for `chiTilde`) composed with `sigmaHat`
  (chain rule; jets `UpperE1SJet`, `UpperE1Sigma`, and for `a <= N` `tauHat(chiTilde a) = lam airySite a` (`mid_point`), `airySite` is `C^3` with `s' ~ a^{-1/3}` (`Special.AirySiteCurve`)).
  Weight: `w(a) = eps_{a,u}^2 = kappa^2 sigmaHat'(chiTilde a)^2 (eta(a) (chiSh)'(a))^2`.  For `a > N`: `UpperE6Weight.weightHyp_wSharp` (heights `coshm1II`).  For `n0 < a <= N`: a NEW `WeightHyp`
  for the real-index middle-band height (`Upsilon`, `Rdel`, `qSub`, `tauReg` at `chiTilde a`): `u(a) = log coshm1_mid(a)` is `LogReg` (`UpperE6LogReg`: `|u'| <= C/a`, `|u''| <= C/a^2`),
  then `LogReg.exp_weight`.  This is the one genuinely new regularity input (the `E1` mid-band modules `UpperE1Mid*` bound sizes `coshm1_k ~ lam k^{2/3}` but not `a`-derivatives);
  start from `UpperE6Tjet` (`T_jets`: `|T'| <= 9/rho`, `|T''| <= 99/rho^2`) and the identity `coshm1_mid_eq` (`UpperE1MidBand`); the only signed term is `-q_sub`: absorb by `coshm1 >= c R (1-e^{..})`.
* C5.3 `UpperE8C5Comb` (~450): the comb sum.  `pair_drift` with `M = n/3` (sites `|k-n| <= M`; the relative weight perturbation `theta` carries the jump of the height formula at `k = n0`
  (`O(lam)`, only for `n <= 2 n0`), the `n^{-2}` from `eps_{n,u} = v'(n) eta_n (1+O(n^{-2}))`, and the truncation at `2N`) gives
  `A_n + B_n[near] = sum_{m=1}^M [log(1+W_n/(m+vs)^2) + log(1+W_n/(m-vs)^2)] + O(W/n + sum w|theta|/(s'^2 m^2))`, `vs = 0` at the node, `W_n = w(n)/s'(n)^2 = eta_n^2 (1+O(n^{-2}))`.
  `sum_{m=1}^M 2 log(1+W/m^2) = log(sinh^2(pi sqrt W)/(pi^2 W)) - tail` by the Euler product (Mathlib `Mathlib/Analysis/SpecialFunctions/Trigonometric/EulerSineProd.lean`, `Complex.tprod_one_add_div_sq`-type;
  at imaginary argument or via `Real.sinh`), tail `sum_{m>M} log(1+W/m^2) <= W/M`.  Far sites `|k-n| > M`: `sum log(1+eps_k^2/(a_n-a_k)^2) <= sum eps_k^2/(a_n-a_k)^2 <= C lam n^{-1/3}` using
  `eps_k^2 <= C eta_k^2 k^{-2/3}` and `eta_k^2 <= C lam k^{2/3}` (`site_data3` third clause, `E1` height bounds) with `|a_n-a_k| >= 1.8|n-k| max(n,k)^{-1/3}` (`UpperE8Sums.sum_weighted`).
* C5.4 `UpperE8C5Main` (~400): `v'(n) = pi |a_n|^{-1/2} (1+O(n^{-2}))`: `airy_energy_asymptotic` at `t = |a_n|` with `Ai(a_n) = 0` (`E = Ai'(a_n)^2`, `|pi E - sqrt t| <= C t^{-5/2}`, relative error `t^{-3} ~ n^{-2}`;
  `UpperE8FTail.energy_close` only has the `C/t` form, so cite `airy_energy_asymptotic` directly).
  `eps_{n,u}/(v'(n) eta_n) = 1 + O(n^{-2})`: `eps_u = kappa sigmaHat'(chiTilde n) eta_n/M_c'(chiSh n)`, `sigmaHat'(chiTilde n) chiTilde'(n) = airySite'(n)` for `n <= N`, `chiTilde'/(chiSh)' = 1 + O(n^{-2} + c^{-2/3} n^{-4/3})`
  (`taper_deriv`, second clause) and `kappa airySite'(n) = d|a|/dn` from the phase relation `(2/3)|a_n|^{3/2} ~ pi(n - 1/4)` (`airyZero_phase_*`).  Combine: `Pi0 n = Q_n T_n/g_n`, `Q_n = eps_n^2` for `n <= N`,
  `Q_n = delta_n^2 + eps_n^2` on the taper (`delta_n^2 <= C n^{-8/3}` gives the additive `C n^{-10/3}` after `/g_n`), `T_n = exp(A_n+B_n+D_n)`; conclude via `|exp x - 1| <= 2|x|` for `|x| <= 1`.
  Taper `N < n <= 2N`: sites are off the Airy curve (use the taper `ScaleHyp` of C5.2); the `1/(2N-n+1)` term is the truncation at `2N` (`eps_k = 0` beyond: `pair_drift` with `M = min(n/3, 2N-n)` and
  the missing sites `sum_{m>2N-n} W/m^2 <= W/(2N-n+1)`).
* C5.5 `UpperE8Cl5` (~200): uniform shell: constants from `site_data3` (`Cs`), `e1` (heights, `c_1`), the `WeightHyp` constants `C_0` (depend only on `P0`), `airyProdTailExcept_le_unif` (`CT`);
  `UniformEstBuf.and` of the clause with C5.0, giving `UniformEstBuf E8Cl5P`.
Risks: (1) C5.2 mid-band `WeightHyp` is new analysis (largest); (2) the `[n <= 2 n0] lam` term must be uniform in `n0` (`theta` jump at `n0` is `O(lam)` relative; `sum_{m >= n-n0} 1/m^2 <= 1/(n-n0)`, check it
  is `O(lam)` for the weights actually present); (3) `pair_drift` needs `n >= n_1(C_0, c_0)`: take `R.n0min := n_1` (a `ParamRange` field).  Order C5.0 -> C5.1 -> C5.2 -> C5.3 -> C5.4 -> C5.5; each leaf is a fresh run.
