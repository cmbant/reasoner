> Status: done; proof route retained for reference. `E1` is proved (`UpperE1Final.e1`, `e1Of` at the datum level; `e1_of_hyps` and its two hypotheses `E1TaperDeriv` and `E1MiddleBand` were discharged in `UpperE1TaperDeriv` and the later modules). Declarations are in `THEOREM_MAP.md` (`FiveTerm/Upper*`); the current state is in `../FIVEU_DESIGN.md` (section 4.5) and `../FIVEW_DESIGN.md`. Historical run log: sentences below about work that is planned, open, blocked, remaining or not yet done are those of the run in which they were written.

# E1 plan (Lemma C11 (1)); branch lean-fiveu-e1; files FiveTerm/UpperE1*.lean

Conjuncts of `E1` (UpperEstimates.lean l.198) -> TeX (constant_term_slit_strip.tex, proof l.959-961 "(1) Near the tip..."):

| # | conjunct | source / reuse | status at planning (all proved) |
|---|----------|----------------|--------|
| 1 | a>=1: Mc(chiSh a)=a-1/4 | Mc continuous, Mc(xi*)=0 (`thetaOutT_zero`, `outerS2`) ; first crossing | planned UpperE1Mc |
| 2 | Mc''(chiSh a)>0 | `rhoUDeriv_ge` (rho_U'>4/3), `outerS4a` (|dphi''|<=C rt^{-3/2}e^{-pi x}) , r_a>=c lambda | planned |
| 3 | Mc'/(c rho_U) in [1/C,C] | `outerS4a`, `rhoU_ge_max` (rho_U>=3 kTip sqrt r), r_a lower bound | planned |
| 4 | 1/(Mc' r) <= C/a | `cumulN_le_half_mul`, cN=a-1/4-dphi/2pi | planned |
| 5 | |Mc''|/Mc'^2 <= C/a | rho_U'/rho_U^2 <= C/(c^-1 ..); `logDeriv_rhoU_bounds` | planned |
| 6 | 1/Mc'(chiSh 1) <= C lam | r_1 >= c lam, rho_U>=3kTip sqrt r | planned |
| 7 | ray x>=xsplit: Mc'~c(1+x), |Mc''|<=Cc, |Mc'''|<=Cc/(1+x) | `rhoU_le_linear`, `outerS4a`; **Mc''' needs dphi''' = -theta_out''' + arctan terms: NOT in Lean** (thetaOutT_data stops at order 2) | Mc',Mc'' planned; Mc''' blocked on `DphiThird` |
| 8 | spacing + site error sigmaHat(chiSh k)-Phi_k, 1<=k<=4N | sigmaHat^{3/2}=cN(1+u)^{3/2}, u=Psi/(c tau); `|Psi|<=C` from `|dphi|<=C sqrt r`; `cumulN_eq_kTip_mul_langerTau`, `lambdaComb` | planned UpperE1Sigma |
| 9 | taper bounds chiTilde vs chiSh (0th, 1st, 2nd, 3rd deriv) | needs tauHat increasing C^3 on [xi*+K lam,inf) (Psi', Psi'' from dphi',dphi''; **3rd deriv needs dphi'''**) ; implicit-function for tauHatInv; airySite from `exists_airySiteCurve`; glue at a=2N (flat theta) | 0th order planned; derivatives blocked on `DphiThird` |
| 10 | |chi1-chiSh 1| + sum_{k=2}^{2N}|chiTilde-chiSh| <= C lam | from 9 (0th order) + chi1 | planned |
| 11 | xi*<chi1, tauHat(chi1)=lam(|a1|+d)/kappa | first crossing of tauHat; only needs |tauHat - tau|<=C/c near tip (|Psi|<=C incl. |c1Delta|<=C) , tauHat->inf | planned UpperE1Tau |
| 12 | heights k>=2: coshm1>0, eta<1/4, eps' in [0,1/8], <= C lam | k<=n0 explicit; k>N `UpperDetuning`; **n0<k<=N needs bound on CsubUp (B0, CFU chart objects, E0/E4 side)** | k<=n0, k>N planned; middle blocked |
| 13 | eta^2<=C lam k^{2/3} (n0<k<=2N), eta^2<=lam (2<=k<=n0) | second: explicit; first: middle band again blocked on CsubUp | partial |
| 14 | Summable exp(-pi chiTilde(j+2)) | chiTilde>=chiSh-C lam k^{..}, `summable_exp_neg_pi_chiQuantile` style; M_c quantiles have x_k >= xi*+ c(k/c)^{1/2}.. | planned |

## Statement issues / proposals (no edit made to UpperEstimates.lean)
1. `E1` should state `xsplit - xi* -> 0` (E4 needs it): proposed extra conjunct
   `|xsplit P0 c - xiStar| <= r_*` for the given `rs` (this is the content of `xsplit_lt_of_E1`, UpperXsplitNear, which derives it under `nu0max <= r^2/24` from the E1 clauses 1 and 9; so it is *already a consequence* once E1 is proved; stating it is only convenience).
2. Clause 7 `|Mc'''| <= C c/(1+x)` and clause 9 (3rd derivatives, `deriv(deriv(deriv chiTilde))`): need `dphi` three times differentiable with
   `|dphi'''(x)| <= C min(r,1)^{-5/2} e^{-pi x}` (TeX: "delta phi''' decay exponentially"). Lean has this only up to order 2 (`OuterS4a`);
   third derivative of theta_out needs a 4th derivative datum for `aRest` (`aRest_deriv_data` stops at d3). Proposal: either add `OuterS4a3`, or weaken
   the two clauses; without it `deriv` of a non-differentiable function is `0` and the clauses would be vacuous/garbage, so they must not be "proved" that way.
3. Heights n0<k<=N: positivity of coshm1 involves `q_sub` (CsubUp, B0 = limUnder ...). Needs `|CsubUp x| <= C` near the tip: E0/E4 input, not E1.

## First session: proved (all guarded, axioms propext/Classical.choice/Quot.sound; `lake build` of UpperE1Ray and UpperE1Summable, which import the whole chain, succeeds):
- Dphi: `dphi_abs_le_sqrt`. Mc: `chiSh_spec`, `quantile_N_bounds`. Rho: `rc_large`.
- Quantile: `quantile_clauses` (conjuncts 1-5, constant 16), `first_site_slope` (6).
- Sigma: `sigmaHat_site_error`, `sigmaHat_spacing` (8, all a>=1 / k>=1).
- Tau: `chi1_spec` (11), `psi_bound`. Taper: `tauHat_lip_below`. TaperBound: `taper_zeroth` (9, 0th order, a<=2N, nu0<=kTip/10).
- Summable: `summable_chiTilde` (14). Ray: `ray_bounds` (7: Mc', Mc'' parts only; uses set_option maxHeartbeats 1000000).

## Second session: proved
Branch `lean-fiveu-e1` (not pushed). New since the first status: 
- `UpperE1Xsplit`: `nsplit_ge`, `xsplit_ge`, `xsplit_lt`.
- `UpperE1Sum`: `chi_sum` (conjunct 10), plus `tauHatInv_lip`, `chi1_close`.
- `UpperE1Height`: `heights_low` (k<=n0), `heights_high` (k>Nsplit; constant uniform in P), `eps_of_eta`, `invMc_le`.
- `UpperE1Theta3`: `thetaOutT_data3` (Theta''' with decay). `UpperE1Dphi3`: `dphi_third` (|dphi'''| <= C min(r,1)^{-5/2} e^{-pi x}, differentiability of dphi'').
- `UpperE1Ray3`: `ray_third` (Mc''' <= C c/(1+x) on x >= xi*+r0, Mc'' differentiable).
- `UpperE1`: `d_small`, `e1_of_hyps (hT : E1TaperDeriv) (hM : E1MiddleBand) : E1`.
The two hypotheses of `e1_of_hyps` (both discharged later):
1. `E1TaperDeriv`: chiTilde' >= 0, |chiTilde'/chiSh' - 1| <= C(a^-2 + c^-2/3 a^-4/3), |chiTilde''| <= C chiTilde'/a, |chiTilde'''| <= C chiTilde'/a^2 (a<=2N).
   Needs: j=1 site error for sigmaHat(chiSh a) - airySitePhi (derivative of `sigmaHat_site_error`, uses `exists_airySiteCurve` s1 and phi1 bounds),
   C^3 regularity of tauHat on [xi*+K lam, inf) (psiDelta', psiDelta'', psiDelta''' from dphi', dphi'', dphi''' and langerTauInv derivatives; only psi_deriv_bound exists), IFT/derivative formula for tauHatInv
   (chiTilde' = s'(a)/tauHat'(chiTilde)), chiSh derivatives from Mc', Mc'', Mc''' (quantile_clauses gives Mc'' > 0, ratios), and glue at a=2N (thetaCut flat).
2. `E1MiddleBand`: heights n0<k<=N: needs |CsubUp| <= C near the tip (E4-branch `ampB0_smooth`, `B0ev_eq_evenPart`, `divQ_ampB0_eq`), sigma_delta(a(x)) ~ delta (E0/ETauReg, not in Lean), and the tauReg/aOfX chart bounds; the clause as stated has `C` chosen before `P` (P0 only) which the TeX gives, but needs c0 after P (n0, CI, Cbuf).
