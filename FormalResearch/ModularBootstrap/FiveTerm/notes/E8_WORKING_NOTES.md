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

# STATUS (end of run 5): (iii) C5.1 and C5.2 (scale part) DONE; mid-band audit below
New modules (all built, guarded, in the umbrella after `UpperE8C5Pos`; commits on `lean-fiveu-e8`):
* `UpperE8C5Alg` (C5.1, DONE, no logs needed): `factor_ratio_sub_one` (`|((x+d)^2+e^2)/(x^2+e^2) - 1| <= 2|d|/|x| + d^2/x^2`),
  `defectTerm u n k` (= that bound with `x = a_n - a_k`, `d = a_k - u_k`, zero unless `2 <= k, k /= n`), `tail_split` (for `AiryProdTailHypothesis 1 u e`,
  `e k = 0` for `k > L`, `Summable defectTerm`, `sum' defectTerm <= S`, `airyProdTailExcept 1 n u e a_n = T`:
  `T = (prod_{k in (Icc 2 L).erase n} (1 + e_k^2/(a_n-a_k)^2)) (1+R)`, `|R| <= exp S - 1`), `pi0_split` (the same for `Pi0 P c n` with
  `Pi0 = Q_n * (T_comb (1+R)) / (a_1 - a_n)`, `L = 2N`).  Route: multiplicative (finite comb product times a ratio product bounded by
  `norm_prod_sub_one_le`), so NO positivity of the factors and no `log` summability.  Left for C5.4: `S <= C c^{-1} log c` from `site_data3`
  (`|a_k - u_k| <= C lam k^{-2/3}`), `UpperE8Dist`/`UpperE8Sums` for the real separations, and `exp S - 1 <= 2S`.
* `UpperE8C5Ext` (C5.2a): `LogRegOn A` (LogReg on `[1,A]`), `logRegOn_log`, `logRegOn_extend` (global `LogReg`, constant `K(C+1)`, equal on `[1,A/2]`),
  `ScaleHyp.of_weight`, `extC K C`, `exists_primitive`, `scaleHyp_extend` (global `ScaleHyp` agreeing with `s` on `[1,A/2]`).  Reason: `pair_drift` wants
  `ScaleHyp`/`WeightHyp` for ALL `a >= 1`, while every interpolation of the design is only controlled on `[1, A]`, `A = k_tip c/4`.
* `UpperE8C5Scale` (C5.2b): `scale_site` for `nu_0 <= k_tip/16` (so `2N <= A/2`): `C0, c1` (depend on `P0` only), for `c >= c1` a global `ScaleHyp t t1 t2 t3 C0`
  with `t k = -uSite P0 c k` for `1 <= k <= 2N` and `t a = kappa sigmaHat(chiTilde a)` for real `1 <= a <= 2N` (`t = (kappa/lam) Sfun`, `Ch_S`, `S_sizes`).
* `UpperE8C5Reg` (C5.2c): `WeightOn A` (WeightHyp on `[1,A]`), `WeightHyp.on`, `.mono`, `.restrict`, `weightOn_extend` (global `WeightHyp`, constant `extC K C`),
  `WeightOn.mul` (`C+D+2CD`), `.add` (`max C D`), `.const_mul`, `weightOn_comp` (f(x(a)) for `f` regular w.r.t. a gauge `rho` and a curve with `|x'| <= Cx rho/a`).

## Mid-band audit (the "genuinely new input" of C5.2), done this run
The weight needed by `pair_drift` is `w = s'^2 W`, `W(a) = (eta(a) xj1(a)/chiTilde'(a))^2` with `eta` the real-index height; `s'` is `ScaleHyp` (done) and
`xj1/chiTilde' = 1 + O(a^-2 + c^-2/3 a^-4/3)` (E1 clause), `chiTilde'` log-regular (`chiTilde_scaleHyp`), `xj1` log-regular (`chiSh_sizes`).  So everything reduces to the
real-index height `H(a) = Upsilon [R Theta - q + C_I R Theta S1 + C_I S2]` (n0 < a <= N, `Theta = 1 - e^{-A}`, `A = 2^{2/3} tauReg(aOfX x) kappa airySite(a)`, `x = chiTilde a`),
which must be a `WeightOn` function (then `eta^2 = arcosh(1+H)^2/(2pi)^2` by `LogReg.arcosh`/`exp_weight`).  It DOES hold, and every ingredient has a source in the tree:
| factor | regularity in x or a | source |
|---|---|---|
| `Upsilon` | `log Upsilon = log(1-|a_1|/(kappa airySite a)) - epsTip(x) + |a_1| lam/(kappa langerTau x)` (`tip_exponent_eq`, `UpperE1MidUps`) | `epsTip_eq` + `Psi`, `vx` (`UpperE6Weight`), `airySite_scaleHyp` (`AirySiteCurve`, C0 = 400000), `langerTau` explicit |
| `R = Rdel(x)` | `|d_x log R| <= 3/rho` and second derivative (`rho = x - xi_*`) | `UpperE6Rder` (`logRdel_deriv_bound`, `logRdel_deriv2_bound`), `T_jets` |
| `A`, `Theta` | `tauReg(aOfX x) = c^{1/3} sigmaDelta`, two-sided `delta/C <= sigmaDelta <= C delta`, `|d_x|,|d_x^2| <= C c^{1/3} delta` on `|x-xi_*| < r_1` | `UpperTauWindow.tau_window` (two-sided `ContDiffAt`, use it, NOT `ETauReg`, whose domain ends at `xsplit` so the endpoint `a = N` would be one-sided); `Theta` positive-regular since `d_a log A = O(1/a)` and `Theta >= min(1/2,A/2)` |
| `q` (signed, `|q| <= RTheta/2`) | `CsubUp` C^2 with bounds on `[xi_*-r0, xi_*+r0]` | `UpperCsubHolo.ecsubReg : ECsubReg` (proved, unconditional) |
| `1/(2 ||F_delta(iy)|| T^{-3/2})` | NOT in the tree as a derivative bound, but elementary: `||F_delta(iy)|| = ||m_delta(iy)|| (1-y^2)/Wslit(y)` (`UpperBandTarget` proof: `||Gout(iy)|| = Wslit y`), `Wslit` explicit (`CombData`), `||m_delta(iy)||^4 = (1+y^2)/(1+(1-delta)^2 y^2)`, `T_xi(x) = y^2` (`TXi_eq`) | NEW calculus (log-derivative `<= C/rho`, second `<= C/rho^2`, uniform in `delta < delta_0`): the one missing analytic input, purely elementary |
| `S1, S2` | positive sums of powers of `a` with constants `c^{-1} log c`, ... | `WeightOn.add/mul` + `rpow` (to add: `WeightOn.rpow` via `logRegOn_log`) |
| `q` vs `RTheta` | `H >= RTheta/2 * Upsilon`, so `|H'| <= C (sum of term sizes)/a <= C' H/a` | `E1MidBand` (`qTheta`, `mid_facts`); to add: "`P + q` with `|q^{(j)}| <= P/(2a^j)` is `WeightOn`" |
Plumbing needed: all of this on `1 <= a <= A'` with `A' >= 2*(4N/3)` and `chiTilde a` in the tip window (`nu_0` small).
Statement issue to watch (NOT a contract error, but a requirement on the parameter range): the matching jump `theta_k` of the heights at `k = N` (mid formula vs `coshm1II(chiSh k)`) must be `O(c^{-1} log c)`
relative, as the TeX (b1) assumes (`vartheta_N`).  It holds iff `e^{-A_N} = c^{-(const) K_delta nu_0^{2/3}} <= c^{-1}` i.e. needs `R.Kmin nu` large (`E1MidQsub`: `A >= (kappa_0/C_sigma) c_s L g^2`),
plus the `Upsilon` cancellation (`(1-|a_1/a_k|) e^{|a_1|/|a_k|(1+..)} = 1 - O(a_k^{-2})`, `a_k^{-2} ~ c^{-4/3}`).  Both are provable from E1MidQsub/E1MidUps; they are an extra obligation of C5.3.

## Revised plan for the next runs
* C5.2d `UpperE8C5Hgt` (mid-band weight): (1) `WeightOn.rpow`, "P+q" lemma; (2) elementary x-calculus for `||F_delta(iy(x))||^{-1}` (and `Wslit`, `m_delta`);
  (3) the factors above composed with `chiTilde` (`weightOn_comp`, gauge `rho = x - xi_*`, `chiTilde' <= C_x rho/a` from `tilde_log_deriv`);
  (4) `W = (eta xj1/chiTilde')^2` and `w = s'^2 W`.  High band `a > N`: `eta^sh(a) = arcosh(1+coshm1II(chiSh a))/(2pi)` from `T_jets` composed with `chiSh` (`chiSh_sizes`),
  the difference to `chiTilde` is `<= C c^{-1}`-relative by `taper_zeroth` + `T_jets` (`|T'| <= 9/rho`).
* C5.3 `pair_drift` with `M = min(n/3, 2N-n)` (note `n = 2N` gives `M = 0`: there the claim is `rel >= 1`, so only `Pi0 <= C M_n` is needed); needs `n >= n_1(C0,c0)` = `R.n0min`;
  Euler product at imaginary argument; far sites `sum_weighted`.
* C5.4/C5.5 as planned (`airy_energy_asymptotic` for `v'(n)`; `|exp x - 1| <= 2|x|`).

# STATUS (end of run 6): C5.2d partially done (calculus + the elementary `q_sub` factor), C5.3 Euler product done
New modules (all built, guarded, in the umbrella after `UpperE8C5Reg` in this order; commits on `lean-fiveu-e8`, not pushed; umbrella NOT built):
* `UpperE8C5Pw`: `WeightOn.rpow` (`f^p`, derivs `p f^p (f1/f)`, `p f^p ((p-1)(f1/f)^2+f2/f)`, const `|p|C+|p||p-1|C^2+|p|C`), `WeightOn.perturb`
  (`P+q`, `|q|<=P/2`, `|q^(j)|<=D P/a^j`, const `2(C+D)`).
* `UpperE8C5Gauge`: `RegX x0 r f f1 f2 C` (tip-gauge regularity on `(x0,x0+r]`, `|f'|<=C f/(x-x0)`, `|f''|<=C f/(x-x0)^2`) and `RegX.toWeightOn`:
  the same function is a `WeightOn A` function of `s = r/(x-x0)` (`f(x0+r/s)`, const `3C`).  DESIGN DECISION: do all of the x-calculus as `WeightOn` in `s`
  (so mul/add/rpow/perturb are free), convert each x-factor once by `RegX.toWeightOn`, and compose with the site curve by `weightOn_comp` with gauge `rho(s)=s`
  and curve `s(a) = r/(chiTilde a - xi_*)` (needs `|s'| <= Cx s/a`, `|s''| <= Cx s/a^2`, i.e. from `tilde_log_deriv`/`chiTilde` jets).
* `UpperE8C5Euler`: `eulerP t n = prod_{j<n}(1+t^2/(j+1)^2)`, `euler_sinh_tendsto` (-> `sinh(pi t)/(pi t)`), `euler_sinh_bounds` (`M>=1`: `P_M <= sinh(pi t)/(pi t) <= P_M exp(t^2/M)`),
  from `Complex.tendsto_euler_sin_prod` at `z = i t`.  Use in C5.3 with `t = sqrt W`: `sum_{m=1}^M log(1+W/m^2)` vs `log(sinh(pi sqrt W)/(pi sqrt W))`, tail in `[0, W/M]`.
* `UpperE8C5Phi`: `phiF delta x = 1/(2 ||F_delta(i y(x))|| T_xi(x)^(-3/2))` (the `q_sub` denominator), `xOf_yOfX` (`x(y(x)) = x`), `uSlit_yOfX`, `phiF_eq`, `phiF_closed`.
* `UpperE8C5Cpt`: `exists_C2_bounds`, `regX_of_C2`: jointly C^2 positive `G(x,delta)` near `[x0,x0+r] x D` (D compact) is `RegX` with ONE constant for all `delta in D`
  (derivatives = `fderiv G (x,delta) (1,0)`, `fderiv (fderiv G) (x,delta) (1,0) (1,0)`); constant `B(r+r^2)/min G`.  Handles every factor smooth through the tip.
* `UpperE8C5PhiReg`: `vv`, `gS (x,delta)` (smooth part of `phiF`), `gS_pos`, `gS_contDiffAt`, `phiF_eq_gS` (`phiF = y^3 gS`), `gS_regX` (RegX, uniform for `delta in [0,1/4]`).
* `UpperE8C5VReg`: `sinh_pi_xiStar`, `cosh_sub_ge` (`cosh(pi x)-sqrt2 >= pi(x-xi_*)`), `N_regX` (`N = cosh(pi x) - sqrt 2` is RegX).
* `UpperE8C5PhiW`: `WeightOn.congr_pos`, `phiF_weightOn`: `exists C>=0, forall delta in (0,1/4], exists w1 w2, WeightOn A (s |-> phiF delta (xi_* + r/s)) w1 w2 C`.
  This was the "one missing analytic input" of the mid-band audit (row `1/(2||F_delta(iy)|| T^{-3/2})`).

Template for the remaining factors (do each as `RegX` then `toWeightOn`, or directly `WeightOn` in `a`):
* smooth through the tip and uniform in a compact parameter: `regX_of_C2` (needs `ContDiffAt` + positivity at each point of `[xi_*,xi_*+r] x D`, via `ContDiffAt.div/.mul/.rpow_const_of_ne/.pow`, see `gS_contDiffAt`);
* vanishing at the tip like a power (`v`, `y^3`): `N_regX` times a smooth positive factor, then `WeightOn.rpow`.
Remaining in C5.2d (nothing of this is started):
 (a) `Rdel` (NOT via compactness: the factor `1/(delta^2+(2-delta)^2 v)` is not smooth uniformly as `delta -> 0`): `Rdel^4 = 1024 v^5(1+(1-delta)^2 v)/((1+v)^9(delta^2+(2-delta)^2 v))`
     (`UpperE6Rder.Rdel_pow4`; that module is NOT built in this worktree, `lake build ...UpperE6Rder` first) is `v^5 (smooth) (delta^2+(2-delta)^2 v)^(-1)`; write `delta^2+(2-delta)^2 v` as `N-regular + const`
     via `WeightOn.add` (const is WeightOn with C=0) with `v` = `N/(cosh+sqrt2)`, then `WeightOn.rpow (1/4)`.  The tree's `logRdel_deriv_bound/deriv2_bound` give the same facts as `|d log R|<=3/rho`.
 (b) `A = 2^(2/3) tauReg(aOfX x) kappa airySite(a)`, `Theta = 1-e^{-A}` (`UpperTauWindow.tau_window`, two-sided `ContDiffAt`, `delta/C <= sigmaDelta <= C delta`; `Theta >= min(1/2,A/2)`; `|Theta'| <= A' e^{-A}`, `A e^{-A}/(1-e^{-A}) <= 1`);
 (c) `Upsilon` (`tip_exponent_eq`, `epsTip_eq`, `airySite_scaleHyp`), `q_sub = CsubUp(x) c^(-1/3) (2^(2/3) kappa sigmaHat)^(1/2) e^{-A'} * phiF` (`ecsubReg`, `phiF_weightOn`), `S1,S2` (`WeightOn.rpow/add`), then
     `WeightOn.perturb` with `P = Upsilon R Theta (...)` and `q = -Upsilon q_sub` (`|q| <= P/2` from `mid_facts`/`qTheta`);
 (d) composition with `s(a) = r/(chiTilde a - xi_*)` (`weightOn_comp`), `W = (eta xj1/chiTilde')^2`, `w = s'^2 W`, high band `a > N` via `T_jets`∘`chiSh`, global `WeightHyp` by `weightOn_extend`.
C5.3 remaining: `pair_drift` with `M = min(n/3, 2N-n)`, relative weight perturbation `theta`, the matching jump at `k = N`, far sites via `sum_weighted`; the Euler product input is now available.
Operational: after a container restart the first `lake env lean` takes ~8 min (cold page cache, CPU idle); subsequent runs take 3 s.  `lake env lean` needs cwd = the worktree.

# STATUS (end of run 7): C5.2d steps 1-2 (and generic pieces of 3, 6) done
New modules (all built, guarded, in the umbrella after `UpperE8C5PhiW` in this order; commits on `lean-fiveu-e8`, not pushed; umbrella NOT built; `UpperE6Rder` olean built in this worktree):
* `UpperE8C5WOn`: `WOn A w C := exists w1 w2, WeightOn A w w1 w2 C` (derivatives hidden) with closure lemmas and explicit constants:
  `WOn.mul` (`C+D+2CD`), `.add` (`max`), `.const_mul` (same C), `.rpow`, `.pow n`, `.inv`, `.const` (C = 0), `.congr_pos`, `.mono`, `.restrict`, `.pos`, `.c0`;
  `vx_wOn : exists C, forall A, WOn A (s |-> vx (xi_* + r/s)) C`.
* `UpperE8C5Rw`: `wOn_ratio` (constant of `v^5 (1+a v)(1+v)^-9 (d+b v)^-1` depends only on that of `v`, uniform in `a,b,d>0`),
  `rdel_wOn : exists C >= 0, forall A delta in (0,1/4], WOn A (s |-> Rdel delta (xi_* + r/s)) C` (step 1 DONE; constant independent of `A`).
* `UpperE8C5Tht`: `WOn.comp` (`f(x(a))`, `f` WOn in `s` on `[1,B]`, `1 <= x <= B`, `|x'| <= Cx x/a`, `|x''| <= Cx x/a^2`; const `Cf Cx+Cf Cx^2+Cf Cx`; this is the step-6 composition with `s(a) = r/(chiTilde a - xi_*)`),
  `WOn.one_sub_exp_neg` (`Theta = 1 - e^{-A}`, const `C+2C^2`; uses `t e^-t <= 1-e^-t`, `t^2 e^-t <= 2(1-e^-t)`),
  `regX_of_bdd` (positive `f`, `|f'|,|f''| <= B f` => `RegX`, const `B(r+r^2)`), `sigma_regX` (`exists r delta0 C`, `y |-> sigmaDelta delta (aOfX y)` is `RegX xi_* r` for all `delta in (0,delta0)`, from `tau_window`, s = 1: this is the two-sided/C^2 input for `A`).
* `UpperE8C5Site`: `airySite1_upper` (`s' <= 6e4 t^{-1/3}`), `airySite_lower` (`s >= c t^{2/3}`), `airySite_wOn : exists C, forall A, WOn A airySite C` (the factor `|a_k| = kappa s(k)` in `A` and `Upsilon`).
Note the `forall A` / `exists C` order: for the mid-band composition the `s`-range bound `B = r/min rho` depends on `c`, so every `s`-factor must have a constant independent of `B`.  `phiF_weightOn` (PhiW) still has `A` before `exists C` (the proof's constants do not depend on `A`: reorder it when composing, as done for `vx_wOn`).

Remaining C5.2d (in order; nothing below is started):
 (2') `A(a) = 2^{2/3} c^{1/3} kappa * sigma(s(a)) * airySite a` as WOn in `a`: `sigma_regX.toWeightOn` (pick r from `sigma_regX`, r <= its window), compose with the curve by `WOn.comp`, multiply by `airySite_wOn`, `const_mul`; then `WOn.one_sub_exp_neg`.  NOTE `tauReg P c (aOfX x) = c^{1/3} sigmaDelta (delta P c) (aOfX x)`, `delta P c < delta0` for `c` large (`delta = K log c / c`).
 (3) `Upsilon(a) = (1 - |a_1|/(kappa s(a))) exp(-eps_tip(x) + |a_1| lam/(kappa langerTau x))` (`tip_exponent_eq` in `UpperA5Skeleton`, `epsTip_eq` in `UpperE6Weight`: `1+eps_tip = Psi (Acoef c) (vx x)`).  Needs: (a) `1 - |a_1|/(kappa s)` WOn for `a >= a_0 > 1` ONLY (it vanishes at a = 1: DESIGN ISSUE: `WeightOn` needs positivity on all of `[1,A]`, so the mid formula needs a regular positive extension to `1 <= a <= n0`, e.g. cutoff `chi(a) mid + (1-chi(a)) const`, or replacing the factor by a regular positive function equal to it for `a >= 2`; the jump of the true heights `coshm1` between `k <= n0` (constant `cosh(2 pi C_I c^{-1/6} delta^{1/2}) - 1`) and the mid formula is the `theta` of `pair_drift`, O(lam) relative only for `n <= 2 n0`);
     (b) `exp` of a log-regular `L` (use `LogRegOn.exp_weight` of `UpperE8C5Ext/Reg`) for `-eps_tip(x(a)) + |a_1| lam/(kappa langerTau x(a))`: `eps_tip = Acoef(c)(v^{-1} - v)` is a `WOn` combo only through `WOn.inv` of `v` (v^{-1} - v is a SUM with a sign: write `eps_tip = Acoef v^{-1} (1 - v^2)`, `1 - v^2 >= 1 - v_max^2 > 0`, `RegX` via `regX_of_C2`), and `1/langerTau(x)` needs a tip-gauge bound for `langerTau` (`|tau'| <= C tau/rho`; check `UpperE6Reg`/`UpperE1Tau*`); bounded by 2|a_1|/kappa (`upsilon_bounds`).
 (3') `q_sub = CsubUp(x) c^{-1/3} (2^{2/3} kappa sigmaHat)^{1/2} e^{-A'} / (2||F_delta(iy)|| TXi^{-3/2})`, `A' = 2^{2/3} tauReg kappa sigmaHat`; `1/(2||F|| T^{-3/2}) = phiF` (`phiF_weightOn`); `CsubUp` signed (`ecsubReg`, C^2 on `[xi_*-r0, xi_*+r0]`): write `q_sub = CsubUp(x) * (positive WOn factors)`, and show `|q_sub^{(j)}| <= D P/a^j` by Leibniz with `CsubUp` bounded jets (not a WOn function: it can be negative), via `mid_facts`/`qTheta` for `|q| <= R Theta/2`.
 (4) `S1 = k^-2 + c^{-1/3}k^{-2/3} + lam k^{-1/3} + c^{-1}log c`, `S2 = c^{-2/3}tauReg k^{-2/3} + c^{-4/3}k^{1/3} + c^{-5/3}k^{2/3} + c^{-2}k`: sums of `a^p` (`WOn.rpow` of `id`, `WOn.const_mul`, `WOn.add`) and `tauReg` (WOn in a by (2')); `S1` has constant 1 + CI ...: in `perturb` they sit inside the `P` part (`P = Upsilon (R Theta (1 + CI S1) + CI S2)`, all positive).
 (5) `WeightOn.perturb` with `q = -Upsilon q_sub`; (6) composition for `R, sigma, phiF, vx` with the curve (WOn.comp done; remaining the CURVE jets: `|s'| <= Cx s/a`, `|s''| <= Cx s/a^2` for `s = r/(chiTilde a - xi_*)` from `tilde_log_deriv`/`chiTilde_scaleHyp`, and `1 <= s <= B` i.e. `chiTilde a - xi_* <= r`, `a <= A'`); `W = (eta xj1/chiTilde')^2`, `w = s'^2 W` (the `ScaleHyp` of `UpperE8C5Scale`);
 (7) high band `a > N`: `UpperE6Weight.weightHyp_wSharp` already gives the WeightHyp of `(etaSharp * xj1)^2` on the chiTilde (height `coshm1II`) for ALL `a >= 1`; so only the matching between `coshm1II(chiTilde a)` and `coshm1II(chiSh a)` (rel. `C c^{-1}`) and the join at `a = N` remain; use `weightOn_extend`.
C5.3 not started.

# STATUS (end of run 8): C5.2d: curve jets, A, Theta, Upsilon DONE (all built, guarded; in the umbrella after `UpperE8C5Site`; commits on `lean-fiveu-e8`, not pushed; umbrella NOT built)
New modules (each `lake build`-ed; 6 olean prerequisites `UpperE6Reg`, `UpperE6Weight` built in this worktree):
* `UpperE8C5Curve`: `wOn_comp_inv` (f WOn on [1,B] in s, `u>0`, `0<=u'<=Cx u/a`, `|u''|<=C0 u'/a`, `r/B<=u<=r` on [1,A]  =>  `a |-> f(r/u a)` is `WOn A`, const `Cf K+Cf K^2+Cf K`,
  `K = Cx + C0 Cx + 2 Cx^2`); `chiTilde_comp` (u = chiTilde - xi_*: `exists K c1, forall c>=c1 r B A Cf f, 0<r -> 0<B -> WOn B f Cf -> (range r/B <= chiTilde-xi <= r on [1,A]) -> WOn A (f(r/(chiTilde-xi)))`).
  This is the step-6 composition for EVERY s-factor (R, sigma, phiF, vx, eps, 1/tau).
* `UpperE8C5Amp`: `lam_rpow_le`, `chiTilde_window` (`chiTilde a - xi_* <= 5/2 (3 nu0/kTip)^(2/3)` for `1<=a<=3N`: smallness of nu0 puts the mid band in the tip window), `chiTilde_mono`
  (monotone, `> xi_*`), `ampA_wOn` (`exists nus>0, forall P, nu0<=nus -> exists K c1 ..., WOn (3N) (2^(2/3) tauReg(aOfX(chiTilde a)) kappa airySite a) K`), `thetaA_wOn` (`1-e^{-A}`).
  Statement note: `nus` is universal, from `sigma_regX`'s window `r` (the tip window of `tau_window` is a fixed number, so the mid band REQUIRES nu0 small: `R.nu0 <= nus`; must be a ParamRange field or hypothesis of C5.3/C5.5).
* `UpperE8C5Low` (the LOWER-END DESIGN, decided): `WeightFrom a0 A w w1 w2 C` (WeightOn on [a0,A]), `WeightFrom.scale`, `hCut(t)=t+thetaCut(t)(1-t)` (`hCut_jets`: C^2, `1<=h<=max(1,t)`, `h=t` for `t>=2`),
  `wOn_extend_below` (ABSOLUTE `K`: any `WeightFrom a0 A` fn, `0<a0<=A`, has a `WOn A` extension `w~(a)=w(a0 h(a/a0))`, const `C K+C K^2+C K`, equal to `w` for `a>=2 a0`),
  `upsFactor_from` (`1 - airySite 1/airySite a` is `WeightFrom a0` for an absolute `a0>=1`, from `airySite_wOn`/`airySite_lower`), `upsFactor_wOn` (its extension is `WOn A`, `A>=a0`).
  CHECK against C5.3 (done): `pair_drift` needs `WeightHyp w ..` on [1,inf) but only evaluates w on [n/2,3n/2] for `n>n0`; with `n0 >= 4 a0` (put `a0` into `R.n0min`) the extension equals the true mid formula on all evaluated points,
  so no cutoff construction is needed, and the extension is scale invariant (constant independent of `a0`, `n0`).  The jump to the true heights of sites `k<=n0` is the existing theta slot.
* `UpperE8C5Tau`: `tau_regX` (`RegX xi_* r langerTau ..` for r<=1, const 5B/4, from `tau_jet` + `langerTau_ge_lin`), `tau_wOn`, `tauInv_wOn` (s-variable, absolute constants).  (The "tip-gauge bound on 1/langerTau" of the notes: LOCATED+PROVED.)
* `UpperE8C5Eps`: `Acoef_pos`, `W1_wOn` (`1-v^2 = 4 sqrt2 cosh/(cosh+sqrt2)^2` smooth positive: `regX_of_C2`), `epsTip_wOn` (`eps_tip(xi_*+r/s)` WOn, const independent of c, A: `eps = Acoef v^-1 (1-v^2)`).
* `UpperE8C5Exp`: `WOn.exp_sub` (`f,g` WOn with const C, `f,g<=M` on [1,A], `0<=M`  =>  `exp(g-f)` WOn, const `2CM+(2CM)^2`).
* `UpperE8C5Eb`: `chiTilde_eps_lower` (`lam c a^(2/3) <= K (chiTilde a - xi_*)` for `1<=a<=kTip c/4`; from `tilde_derivs`/`S_range`/`rtilde_lower` and `chiSh_sizes`), `Acoef_eq_mul_lam`, `epsTip_le` (`eps_tip(x) <= KA lam/(x-xi_*)` on `x-xi_*<=1`),
  `expo_bound` (`eps_tip(chiTilde a)` and `|a_1| lam/(kappa tau(chiTilde a))` both `<= M` for `1<=a<=kTip c/4` with `chiTilde a - xi_* <= 1`).
* `UpperE8C5Ups`: `upsilon_wOn` (HEADLINE: `exists nus>0, forall P (nu0<=nus), exists a0 K c1, forall c>=c1, exists U, WOn (3N) U K` and `U k = Upsilon c (chiTilde k) k` for every integer `2 a0 <= k <= 3N`;
  `U = gt * exp(|a1| lam/(kappa tau) - eps_tip)`, via `tip_exponent_eq`, `airySite_nodes`).
Remaining C5.2d (nothing below started):
 (3') `q_sub` (signed): `qSub P c x = CsubUp x c^(-1/3) (2^(2/3) kappa sigmaHat)^(1/2) exp(-A') / (2||F_delta(iy)|| TXi^(-3/2))`: positive WOn factors (`c^(-1/3)`, `sigmaHat^(1/2)`, `exp(-A')` with `A' = 2^(2/3) tauReg kappa sigmaHat`
     (WOn by `sigma_regX` + `sigmaHat`; `exp(-A')` is `WOn.exp_sub` with f=A', g=0 or `1-Theta`-type), `phiF_weightOn` (REORDER to `exists C` before `forall A` and `forall delta`; its proof constants don't depend on A)) times `CsubUp(chiTilde a)` (signed; `ecsubReg`, C^2 on `[xi_*-r0, xi_*+r0]`);
     show `|q^{(j)}| <= D P/a^j` by Leibniz and `|q| <= P/2` from `mid_facts`/`qTheta` (E1MidBand).
 (4) `S1`, `S2` as sums of `a^p` (`WOn.rpow` of id) and `tauReg` (WOn by `sigma_regX`+`WOn.comp`, as in `ampA_wOn`).
 (5) `WeightOn.perturb` with `P = Upsilon (R Theta (1 + CI S1) + CI S2)`, `q = -Upsilon q_sub`; `R = Rdel` WOn from `rdel_wOn` + `chiTilde_comp` (r from `rdel_wOn`, window as in `ampA_wOn`).
 (6) `W = (eta xj1/chiTilde')^2`, `w = s'^2 W`, high band (`weightHyp_wSharp`), join at `a=N`, `weightOn_extend`.  Pointwise the mid formula at integers `2a0<=k` must equal `coshm1 P c k` for `n0<k<=N` (check `Upsilon`, `Rdel`, `qSub` unfold literally).
C5.3 not started.
* `UpperE8C5Mid` (run 8, later): `comp_all` (for `r>0`, `5/2 (3 nu0/kTip)^(2/3) <= r`, `nu0<=kTip/16`: every `f` with `forall B, WOn B f C` gives `WOn (3N) (a |-> f(r/(chiTilde a - xi_*)))`, const `C K+C K^2+C K`; USE THIS for sigma, phiF, vx ... instead of
  repeating `chiTilde_comp` bookkeeping) and `rdelA_wOn` (`exists nus>0, ... WOn (3N) (Rdel (delta P c) (chiTilde a)) K`, template for the other factors incl. `delta P c in (0,1/4]` from `delta_lt_quarter`).  (5) R is DONE.

# STATUS (end of run 9): C5.2d mid band DONE (q_sub, S1, S2, midH, mid weight, `width_weight_mid`); high band + join OPEN
All new modules built (`lake build` each), guarded, in the umbrella after `UpperE8C5Mid` (order: Csub, QAmp, QSig, S12, Height, Vmid, Wmid), commits on `lean-fiveu-e8`, NOT pushed, umbrella NOT built.
* `UpperE8C5PhiW`: `phiF_weightOn` REORDERED in place: `exists C >= 0, forall A, forall delta in (0,1/4], exists w1 w2, WeightOn A ...` (no other user).
* `UpperE8C5Csub`: `csub_jets` (`exists r0 Cb`, on the open window `(xi_*, xi_*+r0)`: `HasDerivAt CsubUp (deriv CsubUp x)`, `HasDerivAt (deriv CsubUp) (deriv deriv ..)`, `|C|,|C'|,|C''| <= Cb`, from `ecsubReg`),
  `signed_bounds` (Leibniz bounds for `C(x(a)) H(a)`), `signed_hasDeriv`.
* `UpperE8C5QAmp`: `gAmp P c a = c^(-1/3) (2^(2/3) kappa airySite a)^(1/2) phiF delta (chiTilde a)`, `ampAv` (= `A(a)`), `eAmp = exp(-A)`; `chi_upper` (`chiTilde a - xi_* <= K epsA c a`, `1<=a<=3N`: `taper_zeroth` + `chiSh_sizes`; NO real-index `mid_point` needed);
  `gAmp_bounds` (REAL index `1<=a<=3N`: `0 < g <= Q0 g2 R`, `B3 L g2 <= A`, `g2 = c^(-2/3) a^(2/3) <= (3 nu0)^(2/3)`, `chiTilde a - xi_* < 1`; `Q0,B3,c1` depend on P; `nu_s` universal).
* `UpperE8C5QSig`: `thAmp = 1 - eAmp`, `qsAmp = CsubUp(chiTilde a) g e^{-A}`, `nu_window`, `qTheta2` (`Q g2 e^{-A} <= 1 - e^{-A}` from `B g2 <= A`, `2Q <= B`: NO smallness `Q g2 <= 1/2` needed, only `K_delta log c` large, i.e. c large),
  `H_bounds`, `gAmp_wOn` (`WOn (3N)`), `qs_eq_qSub` (`qsAmp k = qSub P c (chiTilde k)`, `2<=k<=N`, via `mid_point`), `qsub_reg` (signed `q`: `|q|<=T/2`, `|q'|<=D T/a`, `|q''|<=D T/a^2`, `T = R Theta`; the jets of `e^{-A} = 1 - Theta` come from `Theta` WOn).
* `UpperE8C5S12`: `wOn_id`, `wOn_rpow_id`, `S1v`, `S2v` (the literal `coshm1` brackets at real index), `s1_wOn` (const independent of c, A, CI), `tauA_wOn`, `s2_wOn`.
* `UpperE8C5Height`: `prod_jets`, `perturb_prod` (`U P0 - U q` is WOn, explicit constant), `midH_wOn` (`W = U (R Theta (1 + CI S1) + CI S2) - U qsAmp` is `WOn (3N)`, constant K independent of `CI`, equals the bracket of `coshm1_mid_eq` at integers `2a0<=k<=N`),
  `midH_coshm1` (for `P : UpperParams` over `P0`: `W k = coshm1 P c k` for `n0 < k`, `2a0 <= k <= N`; `a0,K,c1` depend on `P0` only).
* `UpperE8C5Vmid`: `vMid_weightHyp` (global WeightHyp `V` with `V k = (eta P c k * xj1 P0 c k)^2` for `n0<k`, `2a0<=k<=N`; `logRegOn_log` -> `logRegOn_extend` (agrees on `[1,3N/2]`) -> `LogReg.arcosh` -> `+log xj1` -> `exp_weight`).
* `UpperE8C5Wmid`: `scaleHyp_mono`, `weightHyp_mono`, `wMid_weightHyp` (`w = (t'/chiTilde')^2 V`, common const `C0` for `t` and `w`), `epsU_eq` (`epsU P c k = (t1 k/chiTilde'(k)) (eta xj1)`, `2<=k<=N`, chain rule via `tilde_derivs`/`Ch`),
  `width_weight_mid` (HEADLINE of the mid band: global `ScaleHyp t`, `t k = -uSite k` (`1<=k<=2N`), and for every `P` over `P0` a global `WeightHyp w` with the same `C0` and `w k = epsU P c k ^ 2` for `n0 < k`, `2a0 <= k <= N`).
Consequence (IMPORTANT for C5.3/C5.4): on the mid band the interpolation is EXACT at the integer sites, so `theta_k = 0` for `n0 < k <= N`; `theta` is only needed for `k <= n0` (jump, the `[n<=2n0] lam` slot) and for `k > N`.

## Parameter requirements (for C5.5; NOT contract issues, the prover chooses the ParamRange)
* `nu_0max := min _ nu_s`, `nu_s` = the min of the (universal) `nu_s` of `gAmp_bounds, gAmp_wOn, thetaA_wOn, qsub_reg, upsilon_wOn, rdelA_wOn, s2_wOn, vMid_weightHyp/midH_coshm1` (each is of the form `exists nu_s>0, forall P, nu0<=nu_s -> ...`; all contain `nu0 <= k_tip/16`); then `delta<1/4`, windows `chiTilde-xi_* <= r` all hold for `c >= c_1(P)`.
* `Kmin(nu)`: needed ONLY for the join (`e^{-A} <= c^{-1}` on `[N/2, N]`, `A >= B3 Kdelta log c g2`, `g2 >= (nu0/2)^(2/3)`), see below.
* `n0min`: `R` is chosen BEFORE `P0`, so `n0min` cannot depend on `C0(P0)`, `n_1(C0,c0)`, `a0(P0)`.  (i) `a0` is absolute (it comes from `upsFactor_wOn`; `upsilon_wOn/midH_*` merely state it after `P`: restate with `a0` before `forall P` -- TODO, trivial); take `n0min >= 3 a0` so that integers `k >= 2n/3 > 2 n0/3 >= 2 a0`.
  (ii) the threshold `n >= n_1(C0(P0), c0(P0))` of `pair_drift` is handled WITHOUT `n0min`: the finitely many `n0 < n < n_1(P0)` are absorbed in the constant `C = C(P0)` of `E8Cl5` (it has no buffer dependence but may depend on `P0`):
  there `rel_n >= n^{-2} >= n_1^{-2}`, and `|Pi0 n - M_n| <= Pi0 n + M_n <= (C_T + 1) M_n` using `Pi0 n = eps_n^2 T_n/g_n`, `T_n <= C_T` (`airyProdTailExcept_le_unif`) and `eps_n^2 <= v'(n)^2 coshm1_n/(2 pi^2)` (from `cosh t - 1 >= t^2/2`); so `C >= (C_T+1) n_1^2` works.  (iii) `n0 >= 4 a0` is NOT needed.
* `C_I`: all WOn constants are independent of `C_I` (`const_mul` keeps the constant), so `C0` depends on `P0` only; `c_1` too.

## Remaining for C5.2 (precise)
1. High band `N < k <= 2N` (and `k` near `2N`): `epsU_eq` for `N<k<2N` (interior; at `k = 2N` only a one-sided derivative: `HasDerivWithinAt.unique`, or restrict to `k <= 2N-1`) gives `epsU k = (t1/chiTilde') eta_k xj1(k)` with `eta_k = arcosh(1 + coshm1II(chiSh k))/(2 pi)` (`coshm1` third case);
   `weightHyp_wSharp` (global `WeightHyp` for `(etaSharp a xj1 a)^2`, `etaSharp` uses `chiTilde a`) -> need `|log(eta_k/etaSharp k)| <= C c^{-1} log c`-type from `T_jets` (`|T'| <= 9/rho`) and `taper_zeroth` (`|chiTilde - chiSh| <= C lam (a^{-4/3} + c^{-2/3} a^{-2/3})`, `rho >= lam a^{2/3}/K`): relative `O(a^{-2} + c^{-2/3} a^{-4/3}) = O(c^{-2})` for `a >= N/2`.
2. Join: `w = V_mid` on `a <= N/2`-ish, `V_sharp` for `a >= N`, log-interpolated in `[N/2, N]` with a `thetaCut(a/N)`-type cutoff (`hCut_jets`/`thetaCut_jet`: `LogReg` of `(1-psi) L_mid + psi L_sharp`); requires the TWO-SIDED closeness `|log(coshm1 P c k / coshm1II(chiTilde k))| <= C c^{-1} log c` for integers `N/2 <= k <= N`
   (E6 `coshm1_ge_II` is only the lower half, for `C_I >= 2 C_buf + 8`, `K_delta >= Kmin`; the upper half needs `Upsilon <= (1 + O(a^{-4/3}))/(1+eps_tip)` (`upsilon_lower`'s companion), `1 - Theta <= c^{-3}`, `|q_sub| <= Q c^{-3} R`, `C_I S1 R` vs `C_buf R c^{-1} log c`).  This is the `theta` of `pair_drift` for `N/2 <= k <= N` and is the one genuinely new estimate left in C5.2.
   ALTERNATIVE avoiding the join: use `V_mid` (WOn on `[1,3N]`, agrees with the extension on `[1,3N/2]`) for sites up to `3N/2` and `V_sharp` beyond; any single global `w` needs closeness on the overlap anyway.
3. C5.3 (not started): `pair_drift` with `M = min(n/3, 2N-n)`; weights are exact on `(n0, N]` (no theta), theta only for `k <= n0` and `k > N`.

# STATUS (end of run 10): C5.2 DONE (`width_weight`, the global WeightHyp for the widths, incl. high band and join); C5.3 not started
Commits on `lean-fiveu-e8` (not pushed; umbrella NOT built; all new modules `lake build`-ed individually, guarded, no sorry):
* a0 hoisted before `forall P0` in `upsilon_wOn`, `midH_wOn`, `midH_coshm1`, `vMid_weightHyp`, `wMid_weightHyp`, `width_weight_mid` (`exists a0, 1 <= a0 /\ exists nus, ... forall P0, ... exists C0 c1`). So `R.n0min >= 3 a0` is expressible before P0.
* `epsU_eq` (UpperE8C5Wmid) now for `2 <= k <= 2N` (one-sided derivative at 2N: `uniqueDiffOn_Icc`/`eq_deriv`, no neighbourhood).
* `UpperE8C5Close`: `arcosh_sq_lip` (|arcosh^2(1+x)-arcosh^2(1+y)| <= 2|x-y| for x,y>0: ADDITIVE height closeness gives ADDITIVE closeness of eta^2, NO lower bound on heights needed), `eta_sq_eq`, `arcosh_sq_ge`.
* `UpperE8C5Lower`: `coshm1II_lower` (rho0>0 -> y1>0, coshm1II >= y1 for x >= xi_*+rho0, eps_tip<=1; only used at k=N).
* `UpperE8C5MidClose`: `ell_le_eps`, `lam_mul_pow_ge`, `mid_close` (uses E6 `coshm1_ge_II`+`coshm1_le_II`: for N<2k, k<=N: `|eta_k^2 - etaSharp_k^2| <= C c^-1 log c`; at k=N also etaSharp^2 <= eta^2 <= 2 etaSharp^2, etaSharp>0). Hyp: nu0<=nus, Km(nu0)<=Kdelta, CI>=2Cbuf+8 (the prover's ParamRange: R.Kmin=Km, R.CIlin=8).
* `UpperE8C5HiClose`: `exp_Tf`, `coshm1II_le_two`, `coshm1II_lip` (|II(x)-II(y)| <= 18/rho0 |x-y| on x,y>=xi_*+rho0), `high_close` (N<k<=2N: `|eta_k^2 - etaSharp_k^2| <= C c^-1 log c`, from taper_zeroth/chiSh_sizes/chiTilde_eps_lower; any P with nu0<=kTip/10, no buffer hypotheses).
* `UpperE8C5Interp`: `logReg_interp` (LogReg Lm, Ls (const C), |Lm-Ls|<=BD on [M,2M] -> LogReg L with const 3C+B BD+4BC, L=Lm on a<=M, L=Ls on a>=2M, L convex combination pointwise; B absolute).
* `UpperE8C5WidthAlg`: `wrL`, `weight_ratio_sq` ((t1/chi')^2 V is WeightHyp), `geom_between`.
* `UpperE8C5Width`: `xj1_le_two_mul` (0<xj1<=2 chiTilde' on [nu0 c/4, 2N], from taper_deriv), HEADLINE `width_weight`:
  `exists a0>=1, nus>0, Km, forall P0 (nu0<=nus), exists C0>=0 (P0 only), forall P over P0 (Km<=Kdelta, CI>=2Cbuf+8), exists Ctheta>=0, c1, forall c>=c1, exists t t1 t2 t3 (ScaleHyp C0, t=kappa sigmaHat(chiTilde) on [1,2N], t k = -uSite k),
   exists w (WeightHyp C0), forall k: n0<k, 2a0<=k, k<=2N -> |w k - epsU P c k^2| <= Ctheta * (c^-1 log c) * t1(k)^2`.  (w exact on k<=N/2, geometric interpolation on (N/2,N], w = (t1/chi')^2(etaSharp xj1)^2 beyond N.)
  `Ctheta` depends on P (through CI-Cbuf: see below); `C0` does not.

## STATEMENT ISSUE (E8Cl5, `UpperE8Shell.lean:122`) -- evidence, for C5.3/C5.5
`E8Cl5 _rs C _C' P c _d` has the constant C chosen BEFORE P and the `c^-1 log c` term of `rel_n` carries only C. But the true heights jump at k=N_split: for k<=N the mid formula has the term
`CI R Theta (1-e^{-A}) (... + c^-1 log c)`, for k>N `coshm1 = coshm1II(chiSh k) = R/(1+eps) + Cbuf R c^-1 log c`; so (coshm1 at N) - (coshm1II at chiTilde_N) ~ R (CI - Cbuf) c^-1 log c >= R(Cbuf+8) c^-1 log c (E6 `coshm1_le_II` has C = 2+2(2+2CI A1+CI A2), linear in CI).
For n = N the neighbours k = N+1.. have widths eps_k^2 smaller by relative J ~ (CI-Cbuf) c^-1 log c, so |Pi0 N - M_N|/M_N ~ J * W_N * pi^2/6 with W_N = eta_N^2 ~ (nu0/kTip)^{2/3} fixed (>0 independent of c). Hence |Pi0 N - M_N| <= C rel_N M_N with a buffer-free C is FALSE for CI-Cbuf large.
FIX (statement): the `c^-1 log c` coefficient in `rel_n` (E8Cl5) should be C' (the after-P constant; E8Cl5 already ignores `_C'`), e.g. `(C + C') * c^-1 * log c`; `E8Cl5P_mono` is unaffected in spirit. (n<=n0 jump is absorbed in the `[n<=2n0] lam` slot only if its relative size is O(lam): that jump is `cosh(2 pi CI c^{-1/6} delta^{1/2})-1` vs mid formula: ALSO buffer dependent; check when doing C5.3.)

## C5.3 plan refined (nothing started)
`pi0_split` (UpperE8C5Alg): Pi0 n = (a_n-u_n)^2+eps_n^2) * (prod_{k in [2,2N]\{n}} (1+eps_k^2/(a_n-a_k)^2)) (1+R) / g_n with |R| <= exp S - 1, S >= sum' defectTerm (displacements, `site_data3` clause 1 + `sum_weighted`).
So the comb uses a_k (AIRY zeros): apply `pair_drift` with s = airy curve (|a| = kappa airySite, `airySite_scaleHyp` C0=400000), NOT with t; w = `width_weight`'s w; theta_k := (epsU_k^2 - w k)/w k; the jump term `sum |epsU^2 - w|/(s1(n)^2 m^2)` needs `t1(k)^2 <= C s1(n)^2` for |k-n|<=M (t = -u site curve vs s: compare derivatives: k<=N `mid_point`-type identity tauHat(chiTilde a)=lam airySite a only at integers; for N<k via sigmaHat'(chiTilde) vs airySite': this is the old "C5.4" comparison `t1 ~ s1 (1+O(n^-2+...))`), and W_n = w(n)/s1(n)^2 = eta_n^2 (1+O(n^-2)).
Then: Euler (`euler_sinh_bounds`) for sum_{m<=M} 2 log(1+W/m^2); far sites via `sum_weighted`; M = min(n/3, 2N-n); `n1(C0,c0)` threshold of pair_drift absorbed in C(P0) via the crude bound (see run 9 requirements); high-band truncation at 2N gives the 1/(2N-n+1) term.
Plan order: (1) `t1(k)^2 <= C s1(n)^2` and `W_n` comparison (C5.4-type, uses taper_deriv + airy phase), (2) comb lemma `comb_sum` (pair_drift + Euler), (3) assembly `e8cl5` (+ the statement fix above).

# STATUS (end of run 11): C5.3 (1)-generic and (2) DONE; E8-specific glue (W_n comparison, far sites, assembly `e8cl5`) OPEN
New modules (all `lake build`-ed, guarded, no sorry; added to the umbrella imports after `UpperE8C5Width`, umbrella NOT built; commits on `lean-fiveu-e8`, not pushed):
* `UpperE8C5CombAlg`: `sum_inv_sq_le_two`, `sum_log_eulerP` (sum_{m<=M} log(1+W/m^2) = log eulerP(sqrt W) M), `euler_log_gap` (0 <= log(sinh(pi t)/(pi t)) - log P_M <= t^2/M), `euler_log_le` (0 <= log(sinh/(pi t)) <= 2 t^2), `sum_erase_split` (sum over (Icc 2 L).erase n = sum_m (f(n+m)+f(n-m)) + far sum over {not (n <= k+M and k <= n+M)}).
* `UpperE8C5Comb`: HEADLINE `comb_log` (hC0 hc0): exists C n1 >= 0, forall ScaleHyp s C0, WeightHyp w C0, widths e : N -> R, n M L Wb J with n1 <= n, 2M <= n, n+M <= L, w n/s1 n^2 <= Wb <= c0, 0 <= J,
  |e(n+m)^2 - w(n+m)|, |e(n-m)^2 - w(n-m)| <= J s1(n)^2 (m in [1,M]):
  |sum_{k in (Icc 2 L).erase n} log(1+e_k^2/(s n - s k)^2) - 2 log(sinh(pi sqrt W)/(pi sqrt W))| <= C (Wb/n + J) + 4 Wb/(M+1) + sum_{k far} e_k^2/(s n - s k)^2,  W = w n/s1 n^2.
  (M = 0 allowed; uses `pair_drift` at the node x = s n, theta_k := e(floor k)^2/w k - 1.)  So the Airy comb is: s = airySite (scale 1/kappa), e_k := epsU_k/kappa, w := (width_weight w)/kappa^2 (`weightHyp_smul` with 1/kappa^2 -- needs kappa^-2 > 0), J := Ctheta (c^-1 log c) * C_t / kappa^2 where t1(k)^2 <= C_t (kappa s1 n)^2.
* `UpperE8C5Cmp`: `scale_diff_taylor`, `scale_deriv_cmp`, `abs_sub_aux`, `scale_ratio_cmp` (two ScaleHyp curves, D >= |(t(n+1)-t(n-1)) - (s(n+1)-s(n-1))|, (8/3) C0 e^C0 <= n^2 => |t1 n - s1 n| <= D + 2 C0 e^C0 s1 n/n^2), `scaleHyp_smul`, `weightHyp_smul` (const multiple, kappa > 0).
* `UpperE8C5T1`: `t1_cmp_airy`: width_weight's t (t k = -uSite k, 1<=k<=2N) vs the Airy curve at 3 <= n, n+1 <= 2N:
  |t1 n - kappa airySite1 n| <= (|a_{n+1}-u_{n+1}| + |a_{n-1}-u_{n-1}|) + 2 C0 e^C0 n^-2 kappa airySite1 n (C0 >= 400000).  The displacements are <= Cdelta lam k^-2/3 by `site_data3` clause 1 (ALL k >= 2, including the taper), so the relative error is lam n^-1/3 + n^-2 (`airySite1_lower`: kappa s1 >= kappa n^-1/3/8).  No need for any `mid_point`-type identity at real a.

## Remaining for C5.3 / C5.5 (precise)
(1b) from `t1_cmp_airy` + `airySite1_lower` (UpperE1AiryJ-style, `1/8 t^-1/3 <= airySite1`) get t1(k)^2 <= C_t (kappa airySite1 n)^2 for |k-n| <= n/2 (`ScaleHyp.s1_ratio`), n+1 <= 2N (at n = 2N the allowed relative error [N<n]/(2N-n+1) = 1 is O(1): use the ratio bound only).
(1c) W_n = (w n/kappa^2)/airySite1(n)^2 = eta_n^2 (1 + O(rel)): epsU_n = (t1/chiT') eta_n xj1 (`epsU_eq`), xj1 = chiSh' (check `chiSh` derivative lemma in UpperE1XChain), `taper_deriv` clause 2: |chiT'/chiSh' - 1| <= C(a^-2 + c^-2/3 a^-4/3) (c^-2/3 n^-4/3 <= n^-2 as n <= 2N <= c), `width_weight`: |w - epsU^2| <= Ctheta c^-1 log c t1^2 (ADDITIVE in W: needs a LOWER height bound eta_n^2 >= c' lam n^{2/3} for n <= N, resp. eta_n^2 >= c' for N<n, to turn it relative; for n <= N: (c^-1 log c)/(lam n^2/3) <= lam n^-1/3 once c large -- check against E1 mid lower bounds `coshm1_mid_eq`/`upsilon_lower`).  Then cosh(2 pi sqrt W) - 1 vs coshm1_n (= cosh(2 pi eta_n) - 1): |sqrt W - eta_n| <= C eta_n rel; |cosh a - cosh b| <= |a-b| sinh(max) and sinh(2pi eta)/(cosh -1) <= C/eta for eta <= bounded.
(1d) v'(n) = 1/Ai'(a_n)^2 = kappa airySite1(n) (1 + O(n^-2)): `airy_energy_asymptotic` at t = |a_n| and `airySite_close`: |s1 - Phi'| <= 50000 n^-7/3, Phi' = (2/3)(n-1/4)^-1/3, kappa (2/3) = pi/kappa^{1/2}; Ai'(a_n)^2 = E with |pi E - sqrt|a_n|| <= C |a_n|^-5/2 (relative n^-3 hmm: |a_n|^-5/2/|a_n|^{1/2} = |a_n|^-3 ~ n^-2) and |a_n|^{1/2} = kappa^{1/2} Phi^{1/2}(1 + O(n^-2)).
(2b) far sites: sum_{k in [2,2N]\{n}, |k-n| > M} epsU_k^2/(a_n-a_k)^2 <= C (lam n^{-1/3} + 1/(M+1)-type), via `site_data3` clause 3 (epsU_k^2 <= C eta_k^2 k^{-2/3}), `E1` height bounds (eta_k^2 <= C lam k^{2/3} for k <= N; bounded beyond), `zero_lower`/`airyZero_abs_sub_ge` separations (|a_n-a_k| >= 1.8|n-k| max(n,k)^{-1/3}); the right far block is empty when M = 2N-n, the left far block is k < n - M. NEW generic sum lemma needed (centered at n, range [2, 2N], weight k^{-p}) -- `sum_weighted` is centered at N.
(3) assembly: `pi0_split` (L = 2N, S from `defectTerm` sum: Cdelta lam k^-2/3 / |a_n-a_k| summed over ALL k >= 2, k != n, tail via `sum_tail_four_thirds`; needs another centered-at-n sum lemma), `exp` bounds, n <= N: Q_n = eps_n^2; n > N: Q_n = delta_n^2 + eps_n^2 (additive C n^-10/3), g_n = |a_n| - |a_1|; M_n = (1/Ai'^2)^2 coshm1/(2 pi^2 g_n); crude bound n < n_1(P0) (see "Parameter requirements"); `e8cl5` = `UniformEstBuf.and` with `e8cl5pos`.
## n <= 2 n0 jump (asked in the lead's message): ABSOLUTE constant (no buffer dependence), by analysis (not yet in Lean)
For comb sites k <= n0 the weight w (mid-band extension) differs from epsU_k^2, but only |epsU_k^2 - w_k| <= epsU_k^2 + w_k is needed: epsU_k^2 <= C lam with C ABSOLUTE (`site_data3` clause 2, no buffer) and w_k <= C(P0) lam s1(k)^2 k^{2/3}-type (mid weight, P0 only).  Such k exist in the comb window only for n <= 3 n0/2 + ... <= 2 n0, and contribute sum_{k<=n0} |Delta_k|/(s1(n)^2 (n-k)^2) <= C lam n^{2/3} n0/n^2 to the log-sum, i.e. relative C lam n0^{-1/3}-type <= C lam (n >= n0): absolute (P0-dependent at worst), NOT proportional to C_I or C_buf.  (The earlier worry "cosh(2 pi C_I c^{-1/6} delta^{1/2}) - 1 buffer dependent" concerns the SIZE of the low-band height, which only enters through clause 2 (absolute) here.)  The k = N jump IS buffer dependent (contract amendment) because there both heights are O(1)-comparable, W_N ~ (nu0/kTip)^{2/3} fixed.

# STATUS (end of run 12): C5.3 (1b), (1d), (2b) DONE; weight decision recorded; (1c), (3) OPEN (one new analytic input identified)
New modules (all `lake build`-ed, guarded, no sorry, added to umbrella after `UpperE8C5T1`; umbrella NOT built; commits on `lean-fiveu-e8`, not pushed):
* `UpperE8C5T1Rel`: `rpow_neg23_le`, `t1_rel_airy` (displacement hyp `|a_k-u_k| <= Cd*Lam*k^(-2/3)` for k>=2; n>=3, n+1<=2N, 8/3 C0 e^C0 <= n^2:
  `|t1 n - kappa airySite1 n| <= (24 Cd/kappa Lam n^(-1/3) + 2 C0 e^C0/n^2) (kappa airySite1 n)`), `t1_sq_le` (`|t1 n - sigma| <= rho sigma`, rho<=1, `|k-n|<=n/2` => `t1 k^2 <= 4 e^(2C0) sigma^2`).  Use with Lam = lam c, Cd from `site_data3` clause 1.
* `UpperE8C5VPrime`: `inv_close_alg` (pure real algebra), `third_pow`, `third_neg`, HEADLINE `inv_airyAi'_sq_close`:
  `exists Ca>=0, na, forall n>=na, |1/Ai'(a_n)^2 - kappa s_Ai'(n)| <= Ca n^(-2) (kappa s_Ai'(n))` (absolute constants; na ~ 1001 + 16 Ce).  (step 1d)
* `UpperE8C5Far`: `tail_rpow_le`, `rpow_add_two_le`, `far_sum_le` (centred at n: `sum_{k in far(n,M,L)} max(n,k)^(2/3)/(n-k)^2 <= 6 n^(2/3)/(M+1) + 8 (M+1)^(-1/3)`),
  HEADLINE `far_airy_sum_le` (`0<=f<=A` => `sum_far f_k/(a_n-a_k)^2 <= A/3.24 (6 n^(2/3)/(M+1) + 8 (M+1)^(-1/3))`; the `far` filter is exactly `comb_log`/`sum_erase_split`'s).  (step 2b)
  Use with f = epsU^2 and A = C lam (site_data3 clause 2): far error <= C lam n^(-1/3) when M ~ n/3, and <= C/(M+1) when M = 2N-n (lam n^(2/3) <= lam (2N)^(2/3) is bounded by (nu0/kTip)^(2/3) 2^(2/3)).

## Findings of run 12 (for whoever does (1c)/(3))
1. **The defect sum has no log problem** because `uSite k = airyZero k` for k <= N (UpperEstimates.lean `uSite` def): displacement delta_k = 0 for k <= N.  So `pi0_split`'s S sums only over k > N: `sum_{k>N,k!=n} 2 C lam k^(-2/3)/|a_n-a_k| <= C lam N^(-1/3) (1+log 2N)` ~ c^-1 log c (allowed slot), NOT lam n^(-1/3) log n.  (Summing "over ALL k >= 2" as in the run-11 plan would lose a log n and break the contract.)  Needs a lemma `sum_{N<k, k!=n} k^(-1/3) max(n,k)^(1/3)... /|n-k|`-type; also `Summable (defectTerm ..)`.  For k > 2N use `Upper.Window.uWKB` closeness (existing tail lemmas `dist_tail`, `sum_tail_four_thirds`).
2. **Weight decision (answers the lead's question; the lead's plan is right, but it needs one more analytic estimate).**
   - Using the interpolated `width_weight` (zone [N/2,N]) for n <= N is WRONG for the contract: there the mismatch |w - epsU^2| ~ Ctheta c^-1 log c (buffer dependent, Ctheta ~ C_I - C_buf) at EVERY site of the zone, which gives a non-decaying buffer-dependent error for cells n in (N/2, N) (the contract only allows C' c^-1 log c/(|n-N|+1) with C' buffer dependent).  Hence for n <= N the weight must be the mid weight exactly (w_k = epsU_k^2 for n0<k<=N, `width_weight_mid`), and the mismatch is only allowed for k > N, where it enters through sum_{k>N} w|theta|/(s1^2 m^2), m >= N-n+1 (this is `comb_log`'s `J`-form hypothesis |e_k^2 - w_k| <= J s1(n)^2 — fine as is; no theta-variant needed since comb_log is applied per n and J only multiplies sum 1/m^2 ... NOTE comb_log's final J enters as `C*J` not `C*J*sum 1/m^2`: so for n <= N use a variant that keeps J-weights per site (J_k = J[k>N]); or use J-form with J := Ctheta c^-1 log c * (sup) and exploit that the nonzero-theta sites have m >= N-n+1 only through a per-site form: `comb_log` as stated has J global => error C J (no 1/(N-n+1) decay).  So `comb_log` needs the per-site theta/J form: |e_k^2 - w_k| <= J_k s1(n)^2 with error C sum_m (J_{n+m}+J_{n-m})/m^2 (this is what pair_drift already gives: `C sum_m (w|theta|)/(s1^2 m^2)`).  DONE in run 12: `comb_log_site` (per-site `J : N -> R`, error `C (Wb/n + sum_{m in Icc 1 M} J m/m^2)`; hypotheses `|e(n+-m)^2 - w| <= J m s1(n)^2`), and `comb_log` re-derived from it unchanged (constant 2C).
   - Crux (B): n in (3N/4, N] has comb window [2n/3, 4n/3] crossing N, so a SINGLE smooth global w must equal epsU^2 exactly on k<=N (mid) and be within K c^-1 log c (K may be buffer dependent) of epsU_k^2 = etaSharp-type on N<k<=4N/3.  `width_weight_mid` gives w_mid (WeightHyp, exact for k<=N) but NOTHING proves |w_mid(k) - epsU_k^2| small for N<k<=4N/3: `mid_close` (E6 `coshm1_ge_II/le_II`) is only at integers k<=N, and E6's proofs use `site_inputs`/`mid_facts` which need k<=N.  Two routes: (B1) extend `coshm1_ge_II/le_II` (E6Height/E6HeightUp, ~1000 lines, `hkN` used in `site_inputs`, `mid_facts`, `hf`) to the analytic mid formula `W(a)` (UpperE8C5Height `midH_wOn`) at integers N<k<=4N/3 (there e^{-A} <= c^-3, Upsilon<=..., so W(a) - coshm1II(chiTilde a) = O_{C_I}(c^-1 log c));
     (B2) smooth bridging without new estimates: w := ws + (wm - ws) chi((a-N)/L) with L ~ sqrt(N log c); needs Landau-Kolmogorov from integer closeness |D(k)| <= C c^-1 log c on N/2<=k<=N (`mid_close`) plus |D''| <= C/N^2 (WeightHyp) to get |D'(N)| <= C sqrt(c^-1 log c)/N and then |D(a)| <= C c^-1 log c on [N, N+L]; then regularity of w; ~600 lines new (cutoff jets exist: `hCut_jets`/`thetaCut_jet`).  (B2) uses only existing results; (B1) is more natural.
   - n > N needs NO new input: w := wSharp-based weight (`weightHyp_wSharp`), mismatch on k <= N via `mid_close` (k >= N/2 since window is [2n/3,4n/3] and 2n/3 > 2N/3), buffer-dependent but decaying (m >= n-N+1 > ... ) and `high_close` for k > N (buffer free).  For n <= 3N/4 the window [2n/3,4n/3] lies in k <= N: exact mid weight, no input.
   - Additive->relative: with exact mid weights W_n = epsU_n^2/(kappa s1)^2 = eta_n^2 (t1 xj1/(chiT' kappa s1))^2 EXACTLY (no lower height bound needed); for n>N use `high_close` + lower bound eta_n^2 >= c'>0 (`coshm1II_lower`).
3. **Cell algebra (to be done at (3)):** Pi0 n * g_n = Q_n * Pi_n * (1+R) with Pi_n = exp(sum) = S(sqrt W)^2 e^e where S(a) = sinh(pi a)/(pi a); target M_n g_n = v'^2 eta^2 S(eta)^2 (v' = 1/Ai'^2).  Pi0/M = (Q/(v'^2 eta^2)) (S(sqrt W)/S(eta))^2 e^e (1+R).  Needed: `|log S(a) - log S(b)| <= pi |a-b|` (S increasing; S(a)e^{-pi a} = (1-e^{-2 pi a})/(2 pi a) decreasing) — then |sqrt W - eta| <= eta*rel and eta <= C sqrt(lam) n^(1/3) (n<=N) bounded, so the sinh ratio contributes O(rel).  For n<=N: Q_n = epsU_n^2 (delta_n = 0).  For n>N: Q_n = delta_n^2 + epsU_n^2 with delta_n^2 <= C lam^2 n^(-4/3) <= C n^(-10/3) (the contract's additive slot).
4. Statement note: E8Cl5 already has the amended `C'` on the `c^-1 log c/(|n-N|+1)` term; no further statement change needed.  Threshold bookkeeping: `inv_airyAi'_sq_close` needs n >= na (absolute) and t1_rel_airy needs 8/3 C0 e^C0 <= n^2 (C0 = C0(P0)): both handled by the crude bound for n < n_1(P0) (C >= (C_T+1) n_1^2).

## Remaining (precise, in order)
(a) DONE: `comb_log_site` (UpperE8C5Comb).
(b) (B1) or (B2) above: a global WeightHyp `w` (const C0(P0) after enlarging) with w_k = epsU_k^2 for n0<k<=N, 2a0<=k, and |w_k - epsU_k^2| <= K c^-1 log c * t1(k)^2 for N<k<=4N/3 (K = K(P)); plus the n>N version (can reuse `width_weight`'s sharp part and `mid_close`).
(c) `logS_lip`; W_n vs eta_n^2 lemma (1c) from `epsU_eq`, `t1_rel_airy`, `taper_deriv`, `inv_airyAi'_sq_close`.
(d) defect sum (finding 1) + `Summable`; assembly `e8cl5` (pi0_split with L = 2N), crude bound for n<n_1(P0), `e8cl5pos`, `ParamRange`: `nu0max := min _ nus`, `n0min >= 3 a0`, `Kmin`, `CIlin = 8`; then `e8 := e8_of_clauses` and `e8_final`.

# STATUS (end of run 13): (B2) generic smooth bridge DONE (3 modules, built, guarded, in umbrella after `UpperE8C5Far`; umbrella NOT built); application to E8 data OPEN
Commits on `lean-fiveu-e8` (not pushed): 9db183af (bridge), 82fb79f2 (`high_close` restated, `width_weight` caller updated; `UpperE8C5HiClose`, `UpperE8C5Width` rebuilt OK).
* `UpperE8C5BridgeD.bridge_D_bounds` (pure analysis): D twice differentiable on [N/2,3N/2], |D''|<=M, |D(k)|<=E at integers N/2<k<=N, 1<=L, 4L<N =>
  |D'(N)| <= 2E/L + 2ML, |D'(N+s)-D'(N)| <= M s, |D(N+s)| <= 3E + (5/2) M L^2 (s in [0,L]).  Taylor from the left at N-ceil(L) (`taylor2_symm`), then right.
* `UpperE8C5BridgeCut.bridge_cut`: g = 1 - thetaCut(1+(a-N)/L), g1,g2, |g1|<=B/L, |g2|<=B/L^2, g=0 (a<=N), 1 (a>=N+L), g1=g2=0 off [N,N+L].
* `UpperE8C5Bridge.bridge_weight` (HEADLINE): exists B>0, forall wm ws WeightHyp(C0), ws N <= wm N <= 2 ws N, 1<=L, 4L<N, |wm k - ws k| <= E := L^2 ws(N)/N^2 at integers N/2<k<=N:
  exists w WeightHyp(bridgeC B C0) [bridgeC B C0 = C0 + 25/16 e^C0 B (7+102 C0 e^C0), independent of L,N], w = wm for a<=N, |w a - ws a| <= bridgeK C0 * E for a>=N [bridgeK = 3+30 C0 e^C0].
  Scaling check (done): the bridge works exactly as sketched: L = N sqrt(E/W0) (so E = L^2 W0/N^2, E/L = L W0/N^2 =: P), D'' <= 12 C0 e^C0 W0/N^2, all of |g1 D|, |g1 D1|, |g2 D| are <= const * W0/N * (L/N) resp. W0/N^2 => WeightHyp constant independent of L.  Needs only E <= W0/32 (so 4L<N) and L>=1 (so E >= W0/N^2): choose E := max(E_true, W0/N^2).

## Remaining for goal 1 (application; precise)
Build `bridge_global` in a new module (pattern of `width_weight`, same hypotheses/quantifier order, wm := `width_weight_mid` weight, ws := `weight_ratio_sq` of `weightHyp_wSharp`):
 1. Integer data: for N/2<k<=N, |wm k - ws k| = rho_k |eta_k^2 - etaSharp_k^2| <= 4 t1(k)^2 Cmc eps  (`hdiff`, `hρ` in `width_weight`), eps = c^-1 log c; and t1(k)^2 <= e^{2C0} t1(N)^2 (`ratio_bounds` for t1; ScaleHyp.s1_ratio) => E_true := 4 e^{2C0} Cmc eps t1(N)^2.
 2. W0 = ws N = rho_N etaSharp_N^2 with rho_N >= (2/3)^2 t1(N)^2 (xj1/chiT' >= 2/3 from `taper_deriv`, as in `xj1_le_two_mul`) and a LOWER bound etaSharp_N^2 >= h1 > 0 (absolute-ish const): `coshm1II_lower` with rho0 := epsA(N)/Km >= const (as in `high_close`: `chiTilde_eps_lower`, N >= nu0 c/2, epsA c a = lam c a^(2/3) ~ const at a ~ c), then etaSharp = arcosh(1+coshm1II)/(2 pi).  Gives E_true/W0 <= C eps -> 0.
    Also need an UPPER bound W0 <= C t1(N)^2 (etaSharp_N^2 <= 1: `coshm1II_le_two` + arcosh 3 < 2 pi) to turn the W0/N^2 extra term into t1^2/N^2.
 3. L := N sqrt(max(E_true, W0/N^2)/W0); check 1<=L, 4L<N for c large; apply `bridge_weight`; get w (WeightHyp const bridgeC B C0 + enlargement), w = wm = epsU^2 for n0<k<=N, 2a0<=k, and for N<k<=2N: |w k - epsU_k^2| <= bridgeK*E + |ws - epsU^2| <= K (E_true + W0/N^2) [zone: k<=N+L<=5N/4, use t1(N)^2 <= e^{2C0}... t1(k)^2] + 4 Chc eps t1(k)^2 (`high_close` now `exists C before forall P`).  For k>N+L the first term is 0.
    => J_k = Jbuf [k>N] with Jbuf = K' (eps + 1/N^2) as the contract needs for `comb_log_site`.
 4. n > N: w := ws-weight, mismatch at k<=N: `mid_close` (Cmc eps, decaying through sum 1/(n-k)^2 <= 1/(n-N)).  No bridge needed.
Then goals 2-4 as in "Remaining (precise)" (c),(d) of run 12 (`logS_lip`, W_n vs eta_n^2, defect sum over k>N, `e8cl5`, `e8`, `e8_final`).

# STATUS (end of run 14): goal 1 (`bridge_global`), `logS_lip`, cell algebra, defect sum over k>N DONE (all built, guarded, in umbrella after `UpperE8C5Bridge`; umbrella NOT built); the E8-data assembly `e8cl5` OPEN
Commits on `lean-fiveu-e8` (not pushed): 76b606fa (BridgeData), d862e9d1 (BridgeGlobal), LogS, 600adf2b (CellAlg), ab39762a (Defect).
* `UpperE8C5BridgeData`: `xj1_two_thirds` ((2/3) chi~' <= xj1 on [nu0 c/4, 2N]), `etaSharp_N_bounds` (exists g>0 (P0 only): g <= etaSharp_N^2 <= 1), `arcosh_sq_le_25`.
* `UpperE8C5BridgeGlobal.bridge_global` (HEADLINE; same quantifier shape as `width_weight`; constants a0, nus, Km, then C0 (P0 only; = bridgeC B (max Cm Css)), then P, then Ctheta, c1, c):
  exists ScaleHyp t (const C0; t = -uSite, t = kappa sigmaHat chiTilde) and
  (w WeightHyp C0: (i) w k = epsU^2 for n0<k, 2a0<=k, k<=N  EXACT;  (ii) N<k, 2k<=3N: |w k - epsU_k^2| <= Ctheta (c^-1 log c + 1/N^2) t1(k)^2)  and
  (v WeightHyp C0: |v k - epsU_k^2| <= Ctheta c^-1 log c t1(k)^2 for N<2k, k<=2N).
  => for comb_log_site, n <= N: use w, J_m := Jbuf [n+m>N] with Jbuf = Ctheta (eps + N^-2) * (t1(k)^2/s1(n)^2 ratio, via ScaleHyp.s1_ratio), sum_{m in [1,M]} J_m/m^2 <= Jbuf * 2/(N-n+1) (sites n+m>N have m>=N-n+1; sites n-m<=N have J=0 by exactness (needs n-m>n0, 2a0<=n-m, i.e. n >= 3 n0/2... : otherwise the n<=2n0 jump with [n<=2 n0] lam).  n > N: use v; the window k in [2n/3,4n/3] has k > 2N/3 > N/2 so N<2k holds; J_m = Ctheta eps t1^2/s1^2 (all m); sum_m J/m^2 <= 2J.  Bridge scale: L = N sqrt(max(Q eps, N^-2)), Q = 9 Cwm e^(2Cm)/(4g).
* `UpperE8C5LogS.logS_lip`: |log(sinh(pi a)/(pi a)) - log(sinh(pi b)/(pi b))| <= pi |a-b| (a,b>0).
* `UpperE8C5CellAlg`: `cosh_sub_one_eq` ((cosh(2 pi eta)-1)/(2 pi^2) = eta^2 S(eta)^2), `abs_log_ratio_le` (|a-b|<=x b, x<=1/2 => 0<a, |log(a/b)|<=2x), `rho_alg` (rho = t^2/q^2, |t-sigma|<=x sigma, |q-1|<=y, |v-sigma|<=z sigma: |log(rho/v^2)|<=4(x+y+z), and |rho/sigma^2-1|<=8(x+y) if 4(x+y)<=1),
  HEADLINE `cell_ratio`: Pi = Q*(Prod*(1+R))/G, |log Prod - 2 log S(sqrt W)| <= Ec, |log(Q/(v^2 eta^2))| <= A1, |sqrt W - eta| <= delta, |R|<=r<=1/2, Lambda := A1+2 pi delta+Ec+2r <= 1
  => |Pi - v^2 eta^2 S(eta)^2/G| <= 2 Lambda v^2 eta^2 S(eta)^2/G.  (Main term of E8Cl5 = v^2 eta^2 S(eta)^2/G with v = 1/Ai'(a_n)^2, G = a_1-a_n = |a_n|-|a_1|, eta = eta_n, via `cosh_sub_one_eq` and coshm1 = cosh(2 pi eta)-1 (eta_sq_eq / etaOfCoshm1).)
* `UpperE8C5Defect`: `defect_term_le`, `sum_shift_le`, `sum_tail_43`, HEADLINE `defect_sum_le`: u_k = a_k for 2<=k<=N, |a_k-u_k|<=D k^(-2/3) (k>N), 1<=N, 2<=n<=2N => Summable (defectTerm u n) and tsum <= 5 D N^(-1/3)(5+log 2N) + 40 D^2.  With D = Cd lam (site_data3 clause 1): S <= C c^-1 log c (lam N^-1/3 <= C c^-1; lam^2 <= C c^-1 log c).  Then |R| <= e^S - 1 <= 2S (S <= 1) in `pi0_split` (L = 2N, hL: epsU = 0 for k > 2N by def).

## Remaining for `e8cl5` (precise, in order)
(A) per-cell hypotheses of `cell_ratio` for n0<n<=2N, n >= n1(P0) (crude bound below):
   * G = a_1 - a_n > 0, v = 1/Ai'(a_n)^2 (> 0), eta = eta_n > 0 (E8Cl5Pos / coshm1 > 0: from `mid_close`/E1 `0<coshm1`).  sigma := kappa airySite1 n.
   * Q: n <= N: Q = epsU_n^2 (displacement 0 at n <= N since uSite = airyZero there); Q/(v^2 eta^2) = rho/v^2, rho = (t1 xj1/chi~')^2 = t^2/q^2 with t = t1 n, q = chi~'/xj1 -> `rho_alg` with x = (24 Cd/kappa Lam n^(-1/3) + 2 C0 e^C0/n^2) (`t1_rel_airy`, Lam = lam c, needs 8/3 C0 e^C0 <= n^2, 3 <= n, n+1 <= 2N), y = Cd'(n^-2 + c^(-2/3) n^(-4/3)) <= 2 Cd'/n (`taper_deriv` clause 2; at k in [nu0 c/4, 2N]), z = Ca n^-2 (`inv_airyAi'_sq_close`).  => A1 = 4(x+y+z) = C (lam n^(-1/3) + n^-1?) -- NOTE y is O(c^-1) only for n ~ c; for n small y ~ n^(-2): ok (n^-2 slot) since c^(-2/3) n^(-4/3) <= n^-2 for n <= c.
     n > N: Q = delta_n^2 + epsU_n^2, delta_n = a_n - u_n, delta_n^2 <= (Cd lam n^(-2/3))^2 <= C n^(-10/3)?? (lam n^(2/3)... check: lam^2 n^(-4/3) <= C n^(-10/3) iff lam^2 <= C n^(-2) iff n <= C c^(2/3)... FALSE for n ~ c (lam^2 n^(-4/3) ~ c^(-8/3) vs n^(-10/3) ~ c^(-10/3)).  So split Q = epsU^2 (main) + delta^2 (additive Dd in `cell_ratio` hPi) and the additive piece costs Dd*Prod*(1+R)/G <= C lam^2 n^(-4/3) * n^(-2/3) = C lam^2 n^-2 (G ~ n^(2/3), Prod <= C).  CHECKED (run 14): M coshm1 = v^2 eta^2 S^2/G >= c n^(-4/3) eta^2 and eta_n^2 >= g for N<n<=2N (generalise `etaSharp_N_bounds` from k=N to k in (N,2N] using `high_close` + `coshm1II_lower` with rho0 from `chiTilde_eps_lower`: epsA(k)=lam k^(2/3) >= lam N^(2/3) >= const), so Dd*X <= C lam^2 n^-2 <= C (lam^2 n^(-2/3)) * M coshm1 <= C c^-1 log c * M coshm1 (lam^2 <= C c^(-4/3) <= c^-1 log c): lands in the `c^-1 log c` slot; NO statement problem.  (The contract's `C n^(-10/3)` slot is therefore not even needed.)
   * W := w n / s1(n)^2 with s = airySite, e k = epsU k / kappa (comb scale 1/kappa): `rho_alg` second clause: |rho/sigma^2 - 1| <= 8(x+y) so |sqrt W - eta| <= eta * 8(x+y) (|sqrt u - 1| <= |u-1|) and eta <= eta_max (E1: eta^2 <= C lam k^(2/3) <= C(P0), n<=2N) => delta = eta_max * 8(x+y).
   * Ec: `comb_log_site` with Wb := W (<= c0 = c0(P0) from eta^2 <= C, rho/sigma^2 <= 2), M = floor(n/3) (2M <= n, n+M <= 2N since n <= 2N?? n+M<=L=2N requires n <= 3N/2 for M = n/3: for n in (3N/2, 2N] take M = 2N-n (<= n/3), the far block on the right is then empty and the term 4Wb/(M+1) = 4 Wb/(2N-n+1) is the `[N<n] 1/((2N-n)+1)` slot; far sum by `far_airy_sum_le` (A = C lam, from site_data3 clause 2): C lam (6 n^(2/3)/(M+1) + 8 (M+1)^(-1/3)); with M ~ n/3: C lam n^(-1/3); with M = 2N-n: lam n^(2/3)/(M+1) <= C/(2N-n+1) (lam N^(2/3) <= (nu0/kTip)^(2/3)) plus lam (M+1)^(-1/3).)  J-terms: see above (n<=N: Jbuf*2/(N-n+1), the `C' c^-1 log c/(|n-N|+1)` slot; N<n: J<=Ctheta eps t1^2/s1^2 -> C c^-1 log c).  Wb/n: W/n <= C n^(-1).  TRAP: `comb_log_site`'s n1 and the hypotheses `2M <= n`, `n+M <= L`.
   * R from `pi0_split` (hsum, hS from `defect_sum_le`), r = e^S - 1 <= 2S.
(B) the n <= 2 n0 jump (absolute): for comb sites k <= n0 (or 2a0 > k) the weight w (mid-band extension) differs from epsU_k^2: |epsU_k^2 - w_k| <= epsU_k^2 + w_k <= C lam (site_data3 clause 2 + w bounded by weight regularity) -> J_k = C lam s1(n)^-2...; contributes `[n <= 2 n0] lam`.
(C) crude bound for n0 < n < n1(P0) (CORRECTED run 14: the C n^-2 slot multiplies M coshm1, which is ~ lam-small for n <= N, so an absolute bound of the difference is NOT enough): need Pi0 n <= C(P0) * M_n coshm1_n (Pi0 >= 0, M coshm1 > 0, so |diff| <= (C+1) M coshm1 <= (C+1) n1^2 n^-2 M coshm1).  Upper bound of Pi0 = Q Prod (1+R)/G by (const) eta_n^2: Q <= epsU_n^2 + delta^2 (= rho eta^2 <= 4 t1(n)^2 eta^2 for n<=N; t1(n) <= C(P0) absolute for n <= n1: t1 = node-spacing derivative, `ScaleHyp` ratio chain / `t1_rel_airy` unavailable below its threshold -- use `site_data3` clause 3 instead: epsU_k^2 <= C eta_k^2 k^(-2/3), absolute C!), Prod <= exp(sum eps_k^2/(a_n-a_k)^2) <= C (`far_airy_sum_le` with M = 0 over the whole range, A = C lam: bound C lam (6 n^(2/3) + 8) <= C(P0)), 1+R <= 2, G >= G_min(n1) > 0; and M coshm1 = v^2 eta^2 S^2/G >= (min_{n<=n1} v_n^2 / G_max) eta_n^2 (finite min over n <= n1, absolute positive constants, eta_n^2 S(eta)^2 >= eta_n^2).  So Pi0 <= C(P0) eta_n^2 * (1/G_min) and M coshm1 >= c(P0) eta_n^2: fine, no asymptotics.  For n > N and n < n1 impossible (n1 <= N for c large).
(D) assembly `e8cl5 : UniformEstBuf E8Cl5P`, `e8cl5pos` (coshm1 >= 0 on n0<n<=2N: E1 + `mid_close`/`coshm1_ge_II`), ParamRange (nu0max := min _ nus, Kmin, n0min >= 3 a0, CIlin = 8 (=> 2 Cbuf + 8 <= CI needs CIlin*? check `ParamRange.ok`), then `e8 := e8_of_clauses ...` and `e8_final`.
(run 14 addendum) commit 9b224c03: `etaSharp_high_bounds` (UpperE8C5BridgeData): exists g>0 (P0 only), forall P, exists c1, forall c>=c1, forall k, N<=k<=2N: g <= etaSharp_k^2 <= 1.  With `high_close` (|eta^2 - etaSharp^2| <= C c^-1 log c, k>N) gives eta_k^2 >= g/2 on N<k<=2N for c large (needed for the additive delta_n^2 piece, n>N).  Next step: `e8cl5` per-cell lemma for n0 < n <= N (items (A) above, with `bridge_global` w, `rho_alg`, `cell_ratio`, `defect_sum_le`, `comb_log_site`), then n>N, then (B)-(D).

# STATUS (run 15)
* `bridge_global` strengthened (committed): extra `Ch` (P0-only, after C0) and v-conjunct `forall k, N<k -> k<=2N -> |v k - epsU^2| <= Ch*eps*t1^2` (P0-only constant; Cθ is P-dependent via Cmc and only needed for k<=N). Needed so that n>N cells have a P0-only `c^-1 log c` error (mismatch sites k<=N have m>=n-N).
* `UpperE8C5CombAiry.comb_airy` (built, guarded, committed, in umbrella): comb_log_site on the Airy zeros (s = airySite, e = eps/kappa, w' = w/kappa^2); statement in terms of airyZero, W = w n/(kappa airySite1 n)^2, hyp |eps(n±m)^2 - w(n±m)| <= J m (kappa airySite1 n)^2; n1 may be taken >= 4.
* **STATEMENT ISSUE 2 (E8Cl5, slot `C*[n<=2 n0] lam`)**: C is chosen BEFORE P but n0 is an arbitrary P-parameter >= n0min (UpperParams.n0). At n = n0+1 the left neighbours k<=n0 are LOW-band sites with eta_k^2 ~ c^{-4/3}log c << lam while the mid weight at n has W_n = eta_n^2/(...) ~ lam n0^{2/3}; the missing left comb factor gives a relative error ~ W_n ~ lam n0^{2/3} (not <= C lam with C independent of n0). So the slot must be `C' * lam` (C' after P) or `C*lam*(n0)^{2/3}`; as stated E8Cl5 is (very likely) FALSE for n in (n0, 3n0/2]. The per-cell lemmas below are proved for 3 n0 < 2 n (comb window inside the exact band).
New in run 15 (all built individually, guarded, no sorry, in umbrella after `UpperE8C5Defect`; umbrella NOT built; commits on `lean-fiveu-e8`, not pushed):
* `UpperE8C5CellCore`: `cell_core` (real algebra: Pi = Q Prod (1+R)/G, Q = eta^2 t^2/q^2, |t-σ|<=xσ, |q-1|<=y, |v-σ|<=zσ, W = Q/σ^2, comb bound Ec, |R|<=r => |Pi - v^2 eta^2 S(eta)^2/G| <= 2Λ T, Λ = 4(x+y+z)+16π(x+y)η+Ec+2r) and `cell_slot` (same with bounds Ax,Ay,Az,Ar,AE, η<=1, Λ' := 4(Ax+Ay+Az)+16π(Ax+Ay)+AE+2Ar <= 1 => |Pi-T| <= 2Λ'T).  The data to feed: σ = kappa airySite1 n, t = t1 n, q = chiTilde'/xj1 (xj1 = deriv chiSh via `chiSh_jet`), v = 1/Ai'(a_n)^2, Q = epsU_n^2 (n<=N: a_n = u_n), W = w n/σ^2 = Q/σ^2 (w exact for n0<n<=N), η = eta P c n (0<η<1/4 from E1 conj 9), T = (1/Ai'^2)^2 coshm1/(2π^2 G) via `cosh_sub_one_eq`.
* `UpperE8C5CellAux`: `lam_Npow_le` (lam n^(2/3) <= 1 for n<=N, nu0<=kTip), `lam_eps_bounds` (∃K c1: lam N^(-1/3)(5+log 2N) <= K c⁻¹ log c and lam^2 <= K c⁻¹ log c for c>=c1), `inv_sq_tail_le` (∑_{m=a}^b 1/m^2 <= 2/a).
* `UpperE8C5CellR`: `pi0_factor` (Pi0 = ((a_n-u_n)^2+eps_n^2)(Prod (1+R))/(a_1-a_n), |R| <= 2S, S = 5D N^(-1/3)(5+log 2N)+40D^2 <= 1; hyp |a_k-u_k| <= D k^(-2/3) for k>=2; 2<=n<=2N).
* `UpperE8C5CellComb`: `comb_cell_low` (n<=N, window M = n/3, L = 2N; weight exact on [n-M,N], |eps_k^2-w_k| <= Jb σ^2 for k>N, eps_k^2<=A: |log comb - 2 log S(√W)| <= C(Wb/n + 2Jb/(N-n+1)) + 12Wb/n + 11 A n^(-1/3)).
## Remaining for `e8cl5` (precise), after run 15
(A1) `cell_low` for n0<n<=N, 3 n0<2n, n>=3a0, n>=n1(P0): plumbing only.  Ingredients (all available): `bridge_global` (C0:=max C0 400000 via scaleHyp_mono/weightHyp_mono; w exact on n0<k<=N, 2a0<=k; |w k - epsU^2| <= Cθ(eps+N^-2) t1(k)^2 for N<k, 2k<=3N), `t1_rel_airy` (x = 24Cd/κ lam n^(-1/3) + 2C0e^C0 n^-2, needs hdisp from site_data3 cl.1 with Lam=lam c; n>=3, n+1<=2N, 8/3 C0 e^C0 <= n^2), `t1_sq_le` (t1 k^2 <= 4e^(2C0)σ^2 for |k-n|<=n/2 once x<=1 => Jb := 4e^(2C0)Cθ(eps+N^-2), converts |w-eps^2| <= Cθ.. t1^2 into Jb σ^2), `taper_deriv`/E1 conj 5 (y <= 2CT n^-2, n<=c) with deriv chiSh = xj1, `inv_airyAi'_sq_close` (z = Ca n^-2, n>=na), `pi0_factor` (D = Cd lam; S <= K eps by `lam_eps_bounds`, r = 2S), `comb_cell_low` (Wb := 2 C1 lam n^(2/3), c0 := max 1 (2C1), A := Cd lam from site_data3 cl.2; W = η^2 u <= 2η^2 from rho_alg clause 2; η^2 <= C1 lam n^(2/3) = E1 conj 11), `cell_slot` (η<=1 since η<1/4).  Then slot: n^-2 + lam n^(-1/3) + eps for P0-only C; C' eps/(N-n+1) from Cθ.  Gating Λ'<=1: n >= n1(P0) and c >= c1(P).
(A2) n>N cell: same with v (bridge_global v-conjuncts: Cθ on N<2k, Ch=P0-only on k>N), M = min(n/3, 2N-n) (n+M<=2N), need a `comb_cell_high` (copy of `comb_cell_low`: per-site J_m = Ch eps' for sites >N, Cθ eps for sites <=N (m >= n-N), 4Wb/(M+1) with M+1 >= min(n/3, 2N-n+1) gives the [N<n]/(2N-n+1) slot; far sum with A = Cd lam: lam n^(2/3)/(M+1) <= C/(2N-n+1) when M = 2N-n since lam (2N)^(2/3) <= C(P0)), Q = δ_n^2 + eps_n^2 handled by `cell_ratio`-style additive piece (see run 14 note: Dd X <= C lam^2 n^-2 <= C eps T needs eta_n^2 >= g/2 via `etaSharp_high_bounds` + `high_close`), η^2 in [g/2, 2]: z, y, x as above with n>N (t1_rel_airy needs n+1<=2N: n=2N separately via ratio bound only).  NOTE cell_core assumes Q = η^2 t^2/q^2 exactly (n<=N); for n>N add a version with additive δ_n^2 (Q = ε_n^2 + δ^2).
(B) n<=2n0 : see STATEMENT ISSUE 2 — cells with 3 n0 < 2n are covered by (A1); cells n0 < n <= 3n0/2 are NOT provable with the stated slot (needs C' lam or n0-dependent constant).  Ask the lead to amend `E8Cl5` (move `[n<=2 n0] lam` into the C' group, i.e. `C' * (...)`), then (B) is the crude bound (below) restricted to n <= 3n0/2 with C' depending on n0: |Pi - T| <= Pi + T <= (Cn0) T where for n<=3n0/2 ... Pi0 <= C(n0)·T uses epsU^2 <= C eta^2 n^(-2/3) (site_data3 cl.3) and the comb product bounded by exp(∑ eps_k^2/(a_n-a_k)^2) via `far_airy_sum_le` (M=0, A=Cd lam): Prod <= exp(C lam n^(2/3)) <= C(n0).
(C) crude bound n0<n<n1(P0): Pi0 <= C(P0) T (as in run-14 (C)), so |Pi-T| <= (C+1) T <= (C+1) n1^2 n^-2 T.
(D) assembly: `e8cl5` via `UniformEstBuf` shell (ν0max := min of the `νs`; n0min >= 3 a0 (a0 from bridge_global); CIlin = 8; Kmin = Km), `UniformEstBuf.and` with `e8cl5pos`; then `e8_of_clauses`, `e8_final` (check e8cl1..7 are all proved packages first).

# STATUS (run 16)  [branch lean-fiveu-e8; commits d179534e (cell_low), next two (cell_low n0-jump, comb_cell_high), cell_high]
All built individually (`lake build <module>` success), guarded, no sorry, in umbrella after `UpperE8C5CellComb` (umbrella NOT built).  NOTE: oleans of `UpperE8C5Defect`+downstream were stale after the run-15 rename of `sum_shift_le`; rebuilt (CellR, CellCore, CellComb, T1Rel).
* `UpperE8C5CellComb.comb_cell_low` GENERALISED (n0-jump): extra args `n0`, `J0`, hyps `n0<n`, exact weight only on `n0<k`, `|eps_k^2-w_k| <= J0 sigma^2` for `k<=n0` in the window, window sites `k>N` only up to `n+n/3`; error `C(Wb/n + 2Jb/(N-n+1) + 2J0/(n-n0)) + 12Wb/n + 11 A n^(-1/3)`.
* `UpperE8C5CellLow.cell_low` (HEADLINE, all n0<n<=N, no `3n0<2n`): constants `C0>=4e5, a0>=0, C1,Cs,CT,Ca,K>=0, na` give `n1 A B B0 >=0` (explicit: A = max alpha (max beta 4K), B = 8 Cc e^{2C0}, B0 = 128 Cc (1+e^{C0}) Cs/kappa^2) s.t. for P,c,Cθ, ScaleHyp t (node t k = -uSite k), exact weight w (`w k = epsU^2`, n0<k, 2a0<=k, k<=N; `|w k - epsU^2| <= Cθ(eps+N^-2) t1^2` for N<k, 2k<=3N), `epsU_eq`, site_data3 cl1/cl2 (Cs lam), `S<=K eps`, `K eps<=1`, `inv_airyAi'_sq_close` (Ca,na), `3a0<=n0`, n>=n1, n<=N, n0<n, coshm1>0, eta<1/4, eta^2<=C1 lam n^(2/3), xj1>0, taper `|chiTilde'/xj1-1|<=CT n^-2`, and the bracket `A(n^-2+lam n^(-1/3)+eps) + B Cθ(eps+N^-2)/(N-n+1) + B0 lam n^(2/3)/(n-n0) <= 1`:
  `|Pi0 - T| <= 2 (same bracket) T`, T = (1/Ai'^2)^2/(2pi^2(|a_n|-|a_1|)) * coshm1  (exactly the E8Cl5 main term).  Hyp `c>=1`, `P.ν0<=kTip`.
* `UpperE8C5CellHighComb.comb_cell_high`: comb of a cell N<n, n+1<=2N, window M = min(n/3, 2N-n); per-site J = Jh + [n-m<=N] Jt; error `C(Wb/n+2Jh+2Jt/(n-N)) + 12Wb/n + 4Wb/(2N-n+1) + 11 A n^(-1/3) + 5 A n^(2/3)/(2N-n+1)`.
* `UpperE8C5CellHigh.cell_high` (HEADLINE, `set_option maxHeartbeats 1000000`, 41 s): cell N<n, n+1<=2N.  Constants `C0,Ch,Cs,CT,Ca,K,Kn,g` (g>0) give `n1 A A2 B`; hyps as cell_low except: weight `v` (`|v k - epsU^2| <= Ch eps t1^2` for N<k<=2N; `<= Cθ eps t1^2` for N<2k<=... 2N), `lam^2<=K eps`, `Ch eps<=1/2`, `1/n <= Kn eps`, `g <= eta_n^2`, `eta<1/4`; conclusion `|Pi0-T| <= 2(A(n^-2+lam n^(-1/3)+eps) + A2/(2N-n+1) + B Cθ eps/(n-N+1)) T` under bracket<=1 (A2 = 4+10Cs).  Includes the `delta_n^2` additive piece and the centre mismatch v_n vs eps_n^2 (via `logS_lip`, `sqrt_sub_le`).  No `n^(-10/3)` slot needed.

## Remaining for `e8cl5` (precise, after run 16)
DONE (end of run 16): `UpperE8C5CellCrude.pi0_crude` (built, guarded, committed): hyps `Cs,Cq,Dδ>=0, Vl>0, K>=0`, `K eps <= 1/4`, site_data3 cl1/cl2, `2<=n<=2N`, `eps_n^2 <= Cq eta^2 n^(-2/3)`, `(a_n-u_n)^2 <= Dδ eta^2 n^(-2/3)`, `Vl n^(-1/3) <= 1/Ai'(a_n)^2`, `coshm1>0` give `0<=Pi0 <= 3 e^{9Cs}(Cq+Dδ)/Vl^2 * T`; `abs_sub_le_of_crude` gives `|Pi0-T| <= (Cr+1) T`.  STILL NEEDED for it: a data lemma `∃ Vl>0, ∀ n>=1, Vl n^(-1/3) <= 1/Ai'(a_n)^2` (n>=na from `inv_airyAi'_sq_close` + `airySite1_lower`; n<na finite positivity of Ai'(a_n)).  (C) (original plan, now implemented as above) CRUDE ratio lemma `pi0_crude`: `0 <= Pi0 <= Cr * T` (then `|Pi0-T| <= (Cr+1) T`) for the cells the two cell lemmas cannot take: (i) n0<n<n1(P0) (slot: `(Cr+1) n1^2 n^-2`), (ii) n=2N and 2N-n+1 < 8 A2 (slot: `C/(2N-n+1)`; n=2N needs t1 vs sigma without t1_rel_airy: use `t1_sq_le` at n-1 + airySite1 ratio, or `site_data3` cl.3 `eps_n^2 <= C eta^2 n^(-2/3)` which is absolute), (iii) (low) the gate `Λ'<=1` can fail only for n<n1 or c small: none other.  Plan: Pi0 = (δ²+ε²) Prod (1+R)/G, Prod <= exp(A/3.24 (6 n^(2/3)+8)) (`far_airy_sum_le`, M=0, A=Cs lam, lam n^(2/3)<=2), 1+R<=3, T >= v² η²/G, ε² <= Cs3 η² n^(-2/3) (site_data3 cl.3), v >= Vlow n^(-1/3) (n>=na: `inv_airyAi'_sq_close` + airySite1_lower; n<na: finite positivity of Ai'(a_n)), δ=0 for n<=N, δ² <= Cs² lam² n^(-4/3) and η²>=g/2 for n>N.
(D) UNIFORM ASSEMBLY `e8cl5 : UniformEstBuf E8Cl5` in a new module (shell pattern of `e8cl5pos`/`e8cl4`: take r0 = min of r0's of `e1`, `site_data3`; `R` = ParamRange with ν0max = min (νs of bridge_global) (kTip/10) ..., Kmin = max(Km, ...), CIlin = 8, n0min = max (R.n0min) ⌈3 a0⌉; then C (P0 only) := max over: cell_low/high A, A2, B0, crude Cr·n1², Ch; C' := (B Cθ·...) chosen after P (Cθ from bridge_global; note cell_low needs `eps+N^-2 <= K' eps` for the C' slot: N^-2 <= 4/(ν0² c²)); D, c0 after: all `c1` thresholds incl. Λ'<=1 for n>=n1(P0) ⇒ `A(n^-2+lam n^(-1/3)+eps)<=1/4` etc. (lam<=n^(-2/3) for n<=N; for n>N 1/n <= Kn eps, n>=N>=ν0 c/2).  Data to feed (all proved): `bridge_global` (a0,νs,Km,C0,Ch,Cθ,c1; t,v,w), `e1` (heights, eta<1/4, eta^2 <= C1 lam k^(2/3), taper clause `|chiTilde'/chiSh'-1|<=C(a^-2+c^(-2/3)a^(-4/3))` with chiSh' = xj1 (`chiSh_jet` at a>3/4, c>=c1) and c^(-2/3) n^(-4/3) <= n^-2 for n<=c), `epsU_eq`, `site_data3`, `inv_airyAi'_sq_close`, `lam_eps_bounds`, `etaSharp_high_bounds` + `high_close` (g for n>N), `nsplit_ge` (1/n<=2/(ν0 c)).  CASE SPLIT per n: n<=n0: not in range; n0<n<n1 or tiny-gate: crude; n1<=n<=N: cell_low; N<n, 2N-n+1 >= 8A2 (and n+1<=2N): cell_high; else crude.  Conversion lemma `slot_of`: the 2·bracket·T bound ≤ slot (n^-2, lam n^(-1/3), eps, jump `lam n^(2/3)/(n-n0)`, `[N<n]/(2N-n+1)`, `C' eps/(|n-N|+1)`; for n>N use `1/(n-N) <= 2/(n-N+1)`; for n<=N the slot's `|n-N|+1 = N-n+1`).  Then `e8 := e8_of_clauses e8cl1 e8cl2 e8cl3 e8cl4 (e8cl5.and e8cl5pos ...) e8cl6 e8cl7` and `e8_final`.

# STATUS (run 17)  [branch lean-fiveu-e8; E8 DONE]
Commits: Vl lemma + gate (8e5da075), cl5_core (de9a4550), e8cl5 (3126f835), e8cl5P/e8/e8_final (last commit).  All modules built individually (`lake build` success), guarded, no sorry; umbrella NOT built (imports added after `UpperE8C5CellCrude`).
* `UpperE8C5Cl5Aux`: `inv_airyAi'_sq_lower` (∃ Vl>0, ∀ n≥1, Vl n^(-1/3) ≤ 1/Ai'(a_n)^2), `abs_sub_le_gate` (gate dichotomy: 0<=Pi<=Cr T and (X<=1 -> |Pi-T|<=2XT) give |Pi-T|<=(|Cr|+2) X T; removes every `Λ'<=1` threshold).
* `UpperE8C5Cl5Core`: `slot_low`, `slot_high` (slot conversion) and `cl5_core` (per-n split: cell_low for n1<=n<=N, cell_high for N<n<2N, pi0_crude for n<n1L and n=2N; C = 1+Cr+G(AL+B0L+AH+A2H)+(Cr+1)n1L^2, C' = G(BL+BH)Cθ(1+Kn)); hypotheses at (P,c) are the data facts, N^-2 <= 1/N <= Kn ε.
* `UpperE8Cl5`: `e8cl5P : UniformEstBuf E8Cl5P` (shell: R = merge of E1/site_data3 ranges, νs, kTip/10, Km, CIlin>=8, n0min>=max 2 ⌈3a0⌉; constants C0'=max C0 4e5, K=(5Cs+40Cs²+1)K0, Kn=2/ν0, CT=CE(1+(2ν0)^(2/3)), g=g0/2; thresholds via filter_upwards), `e8cl5` (from e8cl5P by `imp`).  Positivity clause comes from E1 clause I directly (no `.and` needed; `UniformEstBuf.and` would need E8Cl5 monotone alone, which is false).
* `UpperE8Final`: `e8 := e8_of_clauses e8cl1 e8cl2 e8cl3 e8cl4 e8cl5P e8cl6 e8cl7`, `e8_final : E8`.  No clause theorem takes a hypothesis.
Next: nothing in E8; downstream consumers of `E8` (E9..) can now take `e8_final`.  THEOREM_MAP / docs/lean_status update + umbrella build left to the lead.
