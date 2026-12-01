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


# STATUS (end of run 1)
Proved + guarded, all `lake build` OK, branch lean-fiveu-e8 (not pushed):
- UpperE8Pos: wtip_tail_hyp (AiryProdTailHypothesis 1 for every P,c), airyProdTailExcept_real_nonneg, pi0_nonneg (E8 (iii) clause Pi_n(0) >= 0, n>=2, all P,c)
- UpperE8Tail: abs_prod_one_add_sub_one_le, first_sample_close (Re W(a_1)/Ai'(a_1)^2 + d bounded by |d|(e^S-1))
- UpperE8Delta: site_shift_bound (|a_k - u_k| <= K lam k^{-2/3}); UpperE8Eps: eps_sq_bound (eps_{k,u}^2 <= K lam); UpperE8Factor: factor_close, sum_rpow_le, exp_sub_one_le
- UpperE8Site: site_data (UniformEst shell, from e1 + tilde_derivs + chiSh_sizes); UpperE8vi: e8vi : E8vi  (unconditional)
- UpperE8Env: Paper I Lemma G with constant depending only on C_H (airyProdTail_norm_le_unif, airyWindowProd_bound_unif); UpperE8I: e8i : E8i (E8 clause (i), UniformEst shell)
Remaining for E8 (ii)-(v): see table; also E8 = E8i /\ rest needs a shell-combination lemma with monotonicity in C.
