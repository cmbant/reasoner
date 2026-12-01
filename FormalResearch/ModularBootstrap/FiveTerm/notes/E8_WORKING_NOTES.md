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

# NEXT: finish (iv) = bound `I_+- <= C N^{-4/3} log(2N)/R` on the circle of `good_circle_N` (then `E8Cl6` follows with `A`-sup `M`)
`W - f_* = f_* [(1 - d/(a_1-u)) T(u) - 1]`, `T = airyProdTail 1 ..`; `||f_*||/e <= 9 R^{-3/2}/(R-|a_1|)*R ~ C R^{-3/2}` (`airyAiC_norm_sq_le`).
1. `||T - 1|| <= e^S - 1 <= S e^{S_max}`, `S = sum_k (2|delta_k|/D_k + (delta_k^2+eps_k^2)/D_k^2)`, `D_k = |u - a_k|` (complex version of `abs_prod_one_add_sub_one_le`;
   `hasProd_airyProdTail`; `S_max` uniform from the kernel sum `airyGap_kernel_sum` since the circle avoids `gap_k/c0`-discs).
2. Geometry on `|u| = R`, `u = -R e^{i phi}`: `D_k^2 >= (R-|a_k|)^2 + (4/pi^2) R |a_k| phi^2`.  Swap `sum_k` and `int dphi` (Tonelli on finite truncations):
   `int_0^pi dphi/(A^2 + B phi^2) <= pi/(2 A sqrt B)`, `int_0^pi dphi/sqrt(A^2+B phi^2) <= (sqrt2/sqrt B) log(1 + sqrt B pi/A)`.
3. `A_k = |R - |a_k||`: `>= N^{-1/3}(1+|k-N|)/C` for `N/2 <= k <= 2N` (`radius_cell`, `airyZero_separation`), `>= c R` otherwise; `delta_k` (`site_data`: `<= C lam k^{-2/3}`, `0` for `k <= N`),
   `eps_k^2 <= C lam` (`k <= 2N`, `0` beyond), `lam N^{2/3} <= nu_0/k_tip`; harmonic sum `sum 1/(1+|m|) <= 2(1+log 2N)`.  Expected total: `I_+- <= C N^{-1} log(2N) * R^{-3/2}`.
4. First node factor: `|d|/|a_1 - u| <= 2|d|/R`, `|d| <= D c^{-4/3} log c` (`d_le_one`).
Then (iii) cell asymptotics (needs the per-cell Airy phase asymptotics of `T_n`), (v) tail beyond `sigma_split` (DLMF 9.7.9 for `f_*`, quadrature on `(-inf, -R_N]` via (iv) with `A = 1`).
