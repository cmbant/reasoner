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

# NEXT: (v) = `E8Cl7` (smaller than (iii)); plan (no oscillatory asymptotics needed)
Target: `int_{sigma_s}^inf kappa Re W(-kappa s) ds = (1/(pi sqrt kappa)) sigma_s^{-1/2} + |a_1|/(3 pi kappa^{3/2}) sigma_s^{-3/2} + sum_{N<n<=2N} Pi0 n + O(c^{-4/3} log c)`.
With `R := R_N` (good circle) and `u = -kappa s`, the integral is `int_{-inf}^{-kappa sigma_s} Re W du`.
* V1 (exact reduction). `int_R W = sum_{n>=1} Pi_n(d)` (`wtip_quadrature`); `int_{-R}^R W = int_{-R}^R f_* + sum_{k<=N} Pi_k(d) + err`,
  `|err| <= C N^{-4/3} log 2N` (`e8cl6` with `A = 1`, `M = 1`; note the conclusion of `E8Cl6` already contains this bound, and
  `A = 1` is holomorphic); `int_R f_* = sum_n f_*(a_n)/Ai'(a_n)^2 = 0` (`airy_quadrature` for the entire `f_*`, `fAiry_at_zero`,
  `fAiry_differentiable`; envelope `|f_*| <= 9 e (1+|u|)^{-1/2}/|a_1-u|`, bounded near `a_1` because entire); `int_R^inf |W|, |f_*| <= C e^{-cN}` (envelope `e8i` and `e(u) = exp(-4/3 u^{3/2})` for `u>0`).
  Hence `int_{-inf}^{-R} Re W = sum_{k>N} Re Pi_k(d) + int_{-inf}^{-R} f_* + O(N^{-4/3} log N)`.
* V2 (d and the far nodes). `Pi_n(d) = Pi0 n (1 - d/(a_1-a_n))` for `n >= 2`; `sum_{n>2N} Pi0 n = O(N^{-7/3})` (`pi0_tail_sum`);
  `|d| sum_{n>N} Pi0 n/(a_1-a_n) <= C |d| lambda` (tail version of `pi0_div_sum`).  So `sum_{k>N} Pi_k(d) = sum_{N<n<=2N} Pi0 n + O(c^{-4/3} log c)`.
* V3 DONE (`UpperE8FTail.fstar_tail`, guarded; also `energy_close/le`, `h_close`, `boundary_close`).  Statement: for `R >= 10`, `int_{Ioi R} Ai(-t)^2/(t-alpha) dt = R^{-1/2}/pi + alpha/(3 pi) R^{-3/2} + O(R^{-2})`, `alpha = -airyZero 1`.  Original plan text:
* V3 (the Airy tail, exact). `E(t) = Ai'(-t)^2 + t Ai(-t)^2` has `E' = Ai(-t)^2` (`Special.AiryEnergyAsym.hasDerivAt_airyEnergy`) and
  `|pi E(t) - sqrt t| <= C (t^{-3/4}|Ai(-t)| + t^{-5/2}) <= C' t^{-1}` (`airy_energy_asymptotic`, `airyAi_neg_sq` envelope).
  With `alpha = |a_1|`: `int_R^inf Ai(-t)^2/(t-alpha) dt = -E(R)/(R-alpha) + int_R^inf E/(t-alpha)^2` (parts; boundary term at infinity
  vanishes since `E = O(sqrt t)`) `= R^{-1/2}/pi + alpha R^{-3/2}/(3 pi) + O(R^{-2})`; `R^{-2} = O(N^{-4/3})`.
* V4 (matching the radius). `|R_N - kappa sigma_s| = O(N^{-1/3})` (`sigmaHat_site_error` at `k = N`, `|a_N| < R_N <= |a_N| + 3`-type bound from `radius_cell`/`dist` data); the middle piece
  `int_{-R_N}^{-kappa sigma_s} |W| <= N^{-1/3} sup|W| <= C N^{-1/3} (1+R)^{-3/2} = O(N^{-4/3})` (`e8i`), and `R^{-1/2}, R^{-3/2}` change by `O(N^{-4/3})`, `O(N^{-8/3})`.
* V5. change of variables `s -> u = -kappa s` on `Ioi sigma_s` (`integral_comp_mul_left_Ioi`/neg), integrability from `e8i` + `lemma_G`-type `airy_integrable_real`.
Est. 800-1200 lines: V3 (~250) and V1 (~250) are the new analysis; V2, V4, V5 are bookkeeping from existing lemmas.
Note: `E8Cl6` has `C` uniform and `N^{-1/3}/C` clearance; for V4 one wants R_N itself, so re-derive `R_N` from `good_circle_N` (not from the existential in `E8Cl6`) or add `R_N <= |a_N| + 3`-type output.

# THEN (iii) = `E8Cl5` cell asymptotics (2000+ lines): per-cell Airy asymptotics of `T_n`; also prove `h5mono` (`coshm1 >= 0` on `n_0 < n <= 2N`).
