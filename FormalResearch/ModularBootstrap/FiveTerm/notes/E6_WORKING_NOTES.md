# FIVE-U E6 plan (worktree reasoner-fiveu-e1, branch lean-fiveu-e6, files FiveTerm/UpperE6*.lean)

## E6 (UpperEstimates.lean l.347) = Lemma C12 (1) (TeX l.1017-1027).  Statement shell UniformEstBuf (C absolute, C' after P).
For x >= xsplit: (floor) u(x) e^{cL} >= combAmp (1+eps_tip)(1+coshm1II - cos 2pi frac(aTilde))(1 - C c^-1 log c);
(2-sided) |u e^{cL}/(combAmp(1+eps_tip)) - (1+coshm1II - cos(2pi Mc + pi/2))| <= C' c^-1 log c.
u = Re(Ee * BD) at real x; BD(x) = T_{chi1}(x) prod_{k>=2} Q(chi~_k, eps'_k, x) (real, >= 0).

## TeX proof, step by step -> Lean lemmas -> status
S0  real axis: BD(x) real >= 0, pair factors are blaschkePairQ.                       [UpperE6Real]   plan
S1  monotone comparison BD >= BD^II (heights eps'_k >= eps_{II,k}, K1<k<=N)            [UpperE6Real]   plan (needs S1h)
S1h height comparison eta_k^2 - eta_II,k^2 in [0, C(C_I)c^-1 log c] (k in (K1,N]):
      needs Ups_k = 1/(1+eps_tip(chi~_k))(1+O(c^-4/3)), q_sub<=c^-10-type bound, R(chi~_k) vs R(chi^sh_k),
      R lower bound (R >~ 1/log c?), CIlin absolute:  NOT in tree (E1MiddleBand gives only 0<coshm1<=C lam k^{2/3}).
S1t tiny sites 2<=k<=K1: log-ratio O(lam^3 N r0^-2): (eps')^2<=C lam^3 from E1 (eta^2<=C lam k^{2/3}, 1/Mc'<=C lam k^{-1/3}). plan
S2  tip-minus-continuum defect: d_y log T_y(x)|_{xi*} = -(pi/2sqrt2)(y^-2-y^2), airy linear moment (tipShared a),
      int|(chi^sh)''|=O(lam)  -> eps_tip(x)+O(c^-1 e^{-pi x}).   (E2 Tip/Sites has the b-version; the x-real version is new)
S3  midpoint remainders on K1<k<n-j, k>n+j: O(j^-1 + n^-1 log c + c^-1)   (Euler-Maclaurin for log T, UpperE2EM exists for complex F on b-band)
S4  hole |m|<=j, j=c/log c: pair_drift (UpperPairDrift) cancels linear drift; Euler product -> cosh(2 pi eta_II)-cos(2 pi u'). [Euler lemma new: UpperE6Euler]
S5  continuum difference 2 int(log|T_{chi~_a}|-log|T_{chi^sh_a}|) da  = O(c^-1 log c)
S6  identification Ee(x) e^{c(Phi0+L)+DeltaPhi} -> combAmp (real-axis, principal value of Phi0): OuterStrip/K3 real-axis; NOT in tree.
S7  M_c vs aTilde: 2 pi u' -> 2 pi Mc + pi/2.
S8  assembly (floor multiplicative; 2-sided additive from multiplicative + pairs k=N-m shift).

## Verdict (see report): S1h, S5, S6 and the multiplicative real-axis comb asymptotics S2-S4 total >> 3-5k lines (est 10-15k).
Target of this session: S0/S1 generic part, Euler hole product with rate, plan + statement issues.

## STATUS (end of session)  -- e6 : E6 NOT proved
Proved + guarded (branch lean-fiveu-e6, files FiveTerm/UpperE6{Real,Euler,Hole}.lean, lake build OK):
- UpperE6Real: pairProd_real, pairProd_real_mono (blaschkePairQ_mono_eps, infinite product), BDw (comb with arbitrary widths),
  bdw_real_mono, bd_ge_comparison (BDw e (x) <= BD(x), real, x > chi1), uProf_eq (u = Re(Ee) * BD(x), BD(x) >= 0 real).   [S0, S1 generic part]
- UpperE6Euler: sin_sq_norm, euler_tail (rate e^{|w|^2/M}-1 in Euler's sine product), euler_hole (two-sided, holeG/holeD).   [S4 core]
- UpperE6Hole: equi_sum_eq, hole_ratio (|log Gs - log G0 - log((cosh 2pi sqrt W - cos 2pi s)/(1-cos 2pi s))| <= 8(s^2+W)/M),
  hole_sum_asymp (pair_drift o Euler; hypotheses ScaleHyp/WeightHyp of pair_drift).                                          [S4]
Remaining for E6 (sizes: my estimate 8-15k lines):
 S1h height comparison coshm1 k >= coshm1II(chiSh k), K1<k<=N (needs Ups_k=(1+eps_tip)^-1(1+O(c^-4/3)) i.e. d_y K(x,xi*) vs eps_tip,
     |q_sub|<=c^-10 R, R(chi~)-R(chi^sh), R lower bound vs c^-1 log c): 1.5-3k.
 S1t tiny sites k<=K1 (E1 clauses + R<=C(x-xi*)): 0.5k.
 S2-S3 tip defect, midpoint remainders for log T on the real axis (exact-quantile comb): 2-4k.
 S4' ScaleHyp for chiTilde on all a>=1 (glue at a=2N, chiSh jets, xj1/xj2/xj3) and WeightHyp for w=eta_II^2 l^2 (needs |d_x log R_delta|<=C): 1-2k.
 S4'' local pair vs model (log Q = log((pi/2)^2(a^2+e^2)) + smooth), f_1/g_1 cancellation: 1k.
 S5 continuum difference chiTilde vs chiSh on [K1+1/2,2N]: 0.5-1k.
 S6 real-axis identification Ee(x) e^{c(Phi0+L)+DeltaPhi} = combAmp (principal value Phi0 at real x): unknown, probably 2-4k; no Lean input.
 S7,S8 assembly: 0.5-1k.

# ===== Run 2: REUSE TABLE (S-steps -> existing declarations) =====
Survey result. Paper I (Upper/Holes, Upper/Ramped, Upper/Comb) has a *different* statement: floor with FIXED hole j=4 and
constant mu_4>7/10 for the reference comb (hole_limit_K5 err C(n^-1+l_n), designComb_floor with site-shift cost S=O(lambda)).
E6 needs the SHARP asymptotic 1+coshm1II-cos(2 pi u') with c^-1 log c error, an expanding hole j=c/log c and the exact tip factor
(1+eps_tip), so Paper I gives infrastructure only (Peano kernels, midpoint/trapezoid, phiVar, realLogT, riesz_real_identities),
not the step statements.  What matches exactly is the real-axis potential identity.

| step | existing declaration(s) | what differs for B_D | status |
| S0 real axis real>=0, pair=blaschkePairQ | UpperE6Real.pairProd_real, uProf_eq | -- | DONE |
| S1 monotone comparison | UpperE6Real.bdw_real_mono, bd_ge_comparison (blaschkePairQ_mono_eps) | generic | DONE |
| S6 identification | Upper.Comb.riesz_real_identities (U(x)=-L(x), x>=xi*, rieszU=int rho_U log|T_y(x)|); OuterStrip.re_DeltaPhi_real (Re DeltaPhi(x)=1/pi int dphi' log|T|); OuterS3 `‖Ee x‖ exp(Re DeltaPhi x)=‖F_delta(iy)‖` (x>=xi*); UpperE2Pot.potential_eq_integral (2M_c'=c rho_U+dphi'/pi, complex band version); UpperE2Tip.integral_F_eq (change of variables, complex phiZeta version) | real axis: kernel log|T_y(x)| has a log singularity at y=x (integrable), band proof used phiZeta | NEW but short (identity, no estimates) ~0.5k |
| S2 tip defect | UpperA5Skeleton.tip_exponent_eq (-(|a1|lam/kappa) d_y K(x,xi*) = eps_tip - |a1|lam/(kappa tau)), Special.AiryZeroLinearMoment.airyZero_linear_moment (moment_identity), UpperE2Tip.tip_bound (O(lambda) only, complex), UpperAiryMoment.airyLinearMoment | need real-axis x, accuracy c^-1 (not lambda): the sum rule + int|chi''|=O(lambda) + Taylor remainder g_2; E2 only gave O(lambda) | NEW 1.5-2.5k |
| S3 midpoint remainders outside hole | Asymptotics.MidpointRule.midpoint_remainder (|f(c)-int_cell f|<=B/12), Upper.Holes.Peano.midpoint_peano_*, UpperE2EM.trapezoid_tsum, Upper.Comb realLogTSecond (f'' of log T), E2Sites.Fc/F2c derivative chain (complex) | real kernel f''~ chi'^2/(x-chi)^2 + |chi''|/|x-chi| summed over |k-n|>j gives 1/j+... ; needs chi~ jets (E1: chiTilde |chi~'-chi_sh'|, |chi~''|,|chi~'''| clauses) | NEW ~1.5k |
| S4 hole (expanding, |m|<=j, j=c/log c) | UpperPairDrift.pair_drift (b1), UpperPairGamma, UpperE6Euler.euler_hole, UpperE6Hole.hole_ratio/hole_sum_asymp (DONE) ; Paper I Holes/HoleLimit.hole_limit_K5 only j fixed | ScaleHyp for s=chi~ on all a>=N_split (glue at 2N, xj1-xj3 jets) and WeightHyp for w=eta_II^2 l^2 (needs |d_x log R_delta|<=C: NOT in tree) | PARTIAL; hyps ~1-1.5k |
| S4'' local pair vs model | Upper.Comb.Factors (blaschkePairQ formula), E6Hole | log Q(chi,eps,x)=log((pi/2)^2((x-chi)^2+eps^2))+smooth(chi): f_1/g_1 cancellation, |f_1''|+|g_1''|<=C c^-2 | NEW ~1k |
| S5 continuum difference chi~ vs chi_sh | E1 clause |chi~_a-chi_sh_a|<=C lam a^-4/3 ; UpperE2Det/E2Bound (E2 analog: sum_k(phi_{chi~}-phi_{chi_sh}) O(lambda)) | real axis, accuracy c^-1 log c, splits at |a-a~|=2 | NEW ~0.7k |
| S1h height comparison eta_k>=eta_II,k (K1<k<=N) | E1MidUps (Upsilon bounds), A5Skeleton.tip_exponent_eq, E1MidQsub (|q_sub|<=Q g^2 e^-A R), E1Height.Rdel_facts, E1MidTerms | need Ups_k=(1+eps_tip)^-1(1+O(c^-4/3)); R(chi~_k)-R(chi_sh_k) needs |d_x log R_delta|<=C (NOT in tree); R lower bound vs c^-1 log c | NEW ~1.5-2.5k (floor needs only the lower half eta_k>=eta_II,k; 2-sided needs both) |
| S1t tiny sites k<=K1 | E1 clauses eta^2<=C lam k^{2/3}, eps<=C lam | log-ratio O(lam^3 N r0^-2) | NEW 0.5k |
| S7 u' -> M_c(x)+... | E1Mc clauses (Mc(chiSh a)=a-1/4), chiTilde vs chiSh clause | cost O(n^-1+c^-2/3 n^-1/3) on [N,2N] | NEW 0.3k |
| S8 assembly | UpperE6Real (done), E6 statement shell UniformEstBuf | floor mult.; 2-sided additive from mult + pairs k=N-m shift (sum 1/(n-k)^2) | NEW 0.7k |

Re-estimate after table: S6 drops from 2-4k to ~0.5-0.8k (real identities are already in tree: Paper I riesz_real_identities +
OuterS3 modulus identity).  All other steps unchanged.  Total remaining ~8-12k lines.  Order by least coverage:
 (1) S6 real-axis identification  [0.6k]   (2) |d_x log R_delta|<=C + S1h/S1t  [2-3k]  (3) S3/S4'/S4''/S5 real sums [4-5k]  (4) S2 tip [2k]  (5) S7/S8 [1k].

# ===== Run 2: STATUS (end of session) -- e6 : E6 still NOT proved =====
Commits on lean-fiveu-e6 (not pushed): f1567c26 (S6), dcbaf269 (R_delta log-derivatives), 02610015 (S1h), abb8b294 (Theta in quantile coords).
New files (all lake build OK, guards pass [propext, Classical.choice, Quot.sound]):
- UpperE6Pot.lean     thetaPot (Theta(x)=int_{xi*}^inf 2 M_c' log|T_y(x)|), thetaPot_eq (=-cL+Re DeltaPhi), uProf_potential:
                      u e^{cL} = ||F_delta(iy)|| * B_D(x) * e^{-Theta(x)}, B_D(x)=r>=0 real (x>=xi*, x>chi1).   [S6 real-axis identification]
- UpperE6Quant.lean   integral_realLogT_eq, thetaPot_split: Theta = tip integral on (xi*,chi_sh_1] + 2 int_1^inf realLogT x (chi_sh_a) da.
- UpperE6Rder.lean    closed form R_delta^4 = 1024 v^5(1+(1-d)^2 v)/((1+v)^9(d^2+(2-d)^2 v)), v=y^2=(cosh pi x-sqrt2)/(cosh pi x+sqrt2);
                      HasDerivAt (log Rdel) (Dlog), |Dlog|<=3/(x-xi*), HasDerivAt Dlog Dlog2, |Dlog2|<=8/r^2+10/r.   [feeds WeightHyp and R(chi~) vs R(chi_sh)]
- UpperE6HeightAlg/UpperE6Height.lean  S1h: coshm1_ge_II: (nu0<=nu*, Kdelta>=Kmin(nu0), C_I>=2C_buf+8, c>=c1(P)) and N_split<2k, k<=N_split ==>
                      coshm1II P c (chiTilde k) <= coshm1 P c k   (Upsilon >= (1-eta)/(1+eps_tip) [upsilon_lower], A>=3 log c, |q_sub|<=Q c^-3 R, S1>=c^-1 log c).
KEY SIMPLIFICATION for the floor: compare B_D with BDw(e) for e_k = 0 (2<=k<=K1), e_k = etaOfCoshm1(coshm1II(chi~_k))/M_c'(chi_sh_k) (K1<k<=N),
e_k = eps'_k (k>N).  e<=eps' holds by S1h + monotonicity of etaOfCoshm1; S1t (tiny sites) is NOT needed for the floor (only for the two-sided clause,
where eps'_k^2<=C lam^3 from E1 is the whole input).  Evaluating R at chi~_k (not chi_sh_k) avoids the R(chi~) vs R(chi_sh) comparison in S1h;
the mismatch chi~ vs chi_sh for k>N only enters the weight (theta-correction of pair_drift, O(c^-2) relative) and needs |Dlog|<=3/r.

REMAINING for the floor (sizes re-estimated, lines):
 F1 ScaleHyp for chiTilde on a>=1 (E1 gives only `deriv` bounds, not HasDerivAt; tilde_derivs in UpperE1TaperD1 has the HasDerivAt jets for a<=2N; glue at 2N via flat thetaCut; chiSh_calculus beyond) 0.5k
 F2 WeightHyp for w(a)=eta^sharp(a)^2 xj1(a)^2: needs HasDerivAt Real.arcosh (not in Mathlib; log(x+sqrt(x^2-1))), derivative of epsTip (via vx), chain with chiTilde, xj1, xj2  1k
 F3 S3 outside-hole midpoint remainders for 2 realLogT x (chiTilde_a), k in (K1,n-j) U (n+j,inf): realLogTSecond (Paper I Factors) + chiTilde jets   1.5k
 F4 zero-part hole drift: sum_{|m|<=j} log (s_{n+m}-x)^2 vs ell^2 (m-u')^2 (analogue of pair_drift for the zero comb; Euler gives sin^2) + f_1/g_1 smooth parts   1.2k
 F5 S5 continuum difference chiTilde vs chiSh (splits at |a-a~|=2)                                              0.7k
 F6 S2 tip defect: airyZero_linear_moment + int|chi_sh''|=O(lam) + Taylor remainder g_2; real x; accuracy c^-1 (not lam)    2k
 F7 S7/S8 assembly + two-sided clause (k=N-m pair shifts, S1t, u'->M_c+pi/2) + quantifier shell UniformEstBuf (chi1<xsplit, ParamRange)  1.5-2k
Total remaining ~8.5-9.5k lines (was 8-15k).  The pointwise reduction  u e^{cL} >= ||F|| BDw(e)(x) e^{-Theta(x)}  is already available from
uProf_potential + bd_ge_comparison + coshm1_ge_II; the open analytic core is
  Core: BDw(e)(x) e^{-Theta(x)} >= 2 T_xi*(x)^{-3/2} (1+eps_tip(x)) (1+coshm1II(x)-cos(2 pi frac a~(x))) (1 - C c^-1 log c),  x >= xsplit.

# ===== Run 3: F1, F2 DONE (commits 015ade99, 0c0c7f0a, 0d? Gf/Tjet, 7117418b, da825eda) -- e6 : E6 still NOT proved =====
New files (FiveTerm/, all lake build OK, guards [propext, Classical.choice, Quot.sound]):
- UpperE6TildeCh   ch_deriv_of_open, tilde_ch: Ch (chiTilde) (deriv ..) (deriv^2) (deriv^3) at all 1<=a<=kTip c/5 (differentiability half of tilde_derivs)
- UpperE6Scale     pos_of_logderiv (Gronwall from above), tail_alg, epsA_ge, xj_tail (a>2N: |xj2| a<=16 xj1, |xj3| a^2<=Cj xj1),
                   chiTilde_scaleHyp (P hnu): exists C0 c1, forall c>=c1, ScaleHyp (chiTilde P c) (deriv..) (deriv^2) (deriv^3) C0   [F1]
- UpperE6LogReg    LogReg (|u'|<=C/a, |u''|<=C/a^2) calculus: add, const_mul, sub_const, exp_weight (=> WeightHyp), logReg_log,
                   arcoshLog (u |-> log arcosh(1+e^u)): arcoshLog'' = arcoshLog'^2 (t/sinh t - 1), 0<arcoshLog'<=1/2, |arcoshLog''|<=1/4; LogReg.arcosh
- UpperE6Sig       sinh(pi x)-1 >= pi sqrt2 rho + pi^2 rho^2/2; |sigma'| <= 3/(pi rho^2); |Dlog2| <= 16/rho^2 (sharper than abs_Dlog2_le)
- UpperE6Gf        Psi A v=1+A(1/v-v), Fv=1/Psi+kappa, (log Fv)'=g1, g1'=g2, 0<=v g1<=3, |v^2 g2|<=11  (A in [0,1], kappa>=0)
- UpperE6Tjet      T = log Rdel + log Fv(vx): T_jets: |T'|<=9/rho, |T''|<=99/rho^2
- UpperE6Reg       tilde_log_deriv: xiStar<chiTilde a, chiTilde'(a) <= Cx (chiTilde a - xiStar)/a  (a>=1)
- UpperE6Weight    Acoef, kappaB, etaSharp, epsTip_eq (1+epsTip = Psi A (vx x)), coshm1II_eq (= Rdel * Fv A kappa (vx x)), xj_bounds,
                   weightHyp_wSharp (P0 hnu): exists C0 c1 (C0 depends on cutoffs only), forall P with P.toCutoffParams=P0, forall c>=c1,
                   exists w w1 w2, WeightHyp w w1 w2 C0 /\ forall a>=1, w a = (etaSharp P c a * xj1 P0 c a)^2     [F2]
=> hypotheses of pair_drift / hole_sum_asymp are now dischargeable for s = chiTilde and w = wSharp.  The mismatch between
   w(k)=(etaSharp k xj1 k)^2 and the true eps'_k^2 for N<k<=2N (coshm1II at chiSh_k vs chiTilde_k) enters hole_sum_asymp through theta_k.

## Sizing of what remains (re-estimated after F1/F2; ~6-8k lines)
S3 (zero comb outside the hole): per cell |int_cell f(s a) - f(s k)| <= sup|g''|/24, g''=f''(s)s'^2+f'(s)s'', f=realLogT x (Factors: realLogTSecond =
   combHSecond|x-y|+combHSecond(x+y)<0, realLogTDeriv <= 1/|x-y|+pi); |x-s(a)|>=(e^{-C0}/2)|a-n|s'(n) (ScaleHyp.dist_*).  Sum over |k-n|>j: 1/j + log n/n.
   Far cells k>3n/2 need exp decay of combH derivatives.  ~600 lines.  Midpoint_remainder: Asymptotics.MidpointRule.
F4 (zero comb inside the hole): drift of sum log(s_{n+m}-x)^2 is O(M/n) per side (k m^2 varsigma term) and cancels only against the
   INTEGRAL of log|s(a)-x| (not against the equispaced sum): compare cellwise f - f_lin, f_lin=log(s1 |a-n+varsigma|), phi=f-f_lin with
   phi~(k/2)(t-varsigma+varsigma^2/(t+varsigma)): central cells |m|<=1 singular -> treat as pair_drift does (exact +-1 terms).  1.2k lines.
S2 tip (sum rule, real x): airyZero_linear_moment, tip_exponent_eq, tip_bound (complex, O(lambda)); need real-axis, accuracy c^{-1}: ~2k.
S5 chiTilde vs chiSh continuum: E1 clauses |chi~-chi_sh|<=C lam (a^{-4/3}+c^{-2/3}a^{-2/3}) (a<=2N); sum_k O(lam) is not enough (need c^{-1}log c): must
   use the f'-weighted sum, split at |a-a~|=2 as planned.  ~700 lines.
S7/S8 + two-sided + shell: ~1.5k.

# ===== Run 4 (S3 near + F4 linear model) =====
Commits on lean-fiveu-e6: UpperE6Mid (S3a), UpperE6Lin (F4a).
- UpperE6Mid: gSecond (g''=f''(s)s'^2+f'(s)s''), gcomp_hasDerivAt, cell_remainder (<=B/12), gSecond_pt (|g''|<=K(1/u^2+1/(un)+s1n^2+s1n/n), u=|a-n|),
  cellR, cell_near, mid_near: |sum_{m=j+1}^{L} cellR(n+m)+cellR(n-m)| <= K(1/j+(1+log n)/n+n s1n^2+s1n), hyps ScaleHyp, s>=0, xiStar<=x, 2<=n, 1<=j<=L, L+1/2<=n/2, x in cell n.
  Needs only ScaleHyp (no tail). NOT DONE for S3: far cells a>n+L+1/2 and a<n-L-1/2 (see below).
- UpperE6Lin: stirling_rate (Robbins rate), psi_bound, integral_log_shift, holeD_eq, lin_euler:
  3<=M, |vs|<=3/4, cos(2 pi vs)!=1: |log holeG M vs 0 - 2 int_{-(M+1/2)}^{M+1/2} log(t+vs) dt - log(4 sin^2(pi vs))| <= 12/M.
  [log holeG M vs 0 = sum_{|m|<=M} log (m+vs)^2.]  Combined with hole_sum_asymp: log(4 sin^2)+log((cosh-cos)/(1-cos)) = log(2(cosh 2pi sqrt W - cos 2pi vs)) + ... (log 4 sin^2 = log 2 + log(1-cos2pi vs)): constant 2 to be absorbed in combAmp.
PLAN F4b (not done): g=log((s a-x)^2), g_lin=log(s1n^2 (a-n+vs)^2), Delta=g-g_lin.
  * outer cells 2<=|m|<=M (t=a-n,|t|>=3/2): phi''/2 = s2/D - (s1/D)^2+1/(t+vs)^2, eps:=s1(a)/D-1/(t+vs) = N/(D T), |N|<=4C0e^{C0}s1n^2 t^2/n via MVT
    (s(a)-s(n)=s1(xi)t), |D|>=q|t|s1n (dist_right/left), |T|>=s1n|t|/2 => |eps|<=Ceps/n, |phi''|<=K1/(n|t|)+K2/n^2; sum <= K(1+log n)/n.
  * central cells |m|<=1 (singularities a*, n-vs lie in [n-3/4,n+3/4]): sum side: m=0 exact (D(n)=s1n*vs), m=+-1 via Taylor (needs n>=n1);
    integral side: a* zero of D (IVT), D=s1(xi)(a-a*): log D^2 = 2 log|a-a*|+2 log s1n+rho, |rho|<=12C0/n; shift delta=(n-vs)-a*, |delta|<=C|vs|/n;
    int of log|u| explicit (integral_log), difference <= 2|delta| log 3.  Integrability of g on central region via Integrable.mono' (measurable, dominated by |2log|a-a*||+C).
  * far cells (S3-far): need tail hypotheses on s1 (s1(a)*a in [b,B] for a>=n/2 in application) and an exp-decay sum for the left cells; use the integral
    form |R|<=(1/8) int_cell |g''| (midpoint_peano_eq) so sums become integrals int |f''(y)| s1 dy <= sup s1 * |f'|.

## Run 4 final status: F4 DONE; S3 near DONE; S3 far OPEN
Files (FiveTerm/, all `lake build` OK, guards pass): UpperE6Mid (340), UpperE6Lin (257), UpperE6Zero (400), UpperE6Cen (312), UpperE6CenInt (116), UpperE6ZeroHole (~330).
F4 headline `UpperE6.zero_hole` (UpperE6ZeroHole): C0>=0 => exists K>=0, forall ScaleHyp s.., x, n M : N, 3C0+2<=n, 4 C0 e^{C0}<=n, 3<=n, x in cell n,
  cos(2 pi vs)!=1 (vs=(s n-x)/s1 n), 3<=M, M+1/2<=n/2:
  g=log((s a-x)^2) IntervalIntegrable on [n-(M+1/2), n+(M+1/2)] and
  |(g n + sum_{m in Icc 1 M}(g(n+m)+g(n-m))) - int g - log(4 sin^2(pi vs))| <= 12/M + K (1+log n)/n.
  Use with hole_sum_asymp (UpperE6Hole): log(4 sin^2) + log((cosh-cos)/(1-cos)) = log 2 + log(cosh 2 pi sqrt W - cos 2 pi vs) + log 2?? -- 1-cos(2 pi vs)=2 sin^2(pi vs), so
  log(4 sin^2)-log(1-cos)=log 2; constant factor 2 goes into combAmp (S6/S8).
Sub-results: phi2_pt/cell_phi/outer_sum (outer cells 2<=|m|<=M of phi=g-g_lin, O((1+log n)/n)), central_phi (cells |m|<=1, K=(18e^{C0}+30)C0),
  phi_range (induction gluing), lin_part (Euler+Stirling), logD_factor, b_sub_varsigma, intP_bound.
NOT yet connected: the hole sum uses g with the *same* s as ScaleHyp; the full comb also needs the smooth part f_x - log|x-y| (f = realLogT): inside the hole
  use mid_near-style cell remainder for h(y)=realLogT x y - log|x-y| (|h''|<=C on [xiStar,.) near diagonal? needs combH'' bounds) -- NOT done; sum over 2M cells of
  |h''|s1^2<=C M s1^2 = O(c^-1/log c).
S3 FAR (open): cells k>n+L+1/2 and k<n-L-1/2, L+1/2<=n/2.  Plan: use the Peano form |R|<=(1/8)int_cell|g''| (midpoint_peano_eq, needs g'' continuous on cell) so far sums become
  integrals; |g''|<=|f''(s)|s1^2+|f'(s)||s2|.  Needs tail hypotheses (the generic ScaleHyp does not give them): s1(a) a in [b,B] for a>=n/2 (true for chiTilde/chiSh, a>=N), s1<=sigma_max
  for all a; for left cells use |f''(y)|<=C e^{-pi(x-y)} (x-y>=1/2) and sum s1(a) e^{pi s(a)} <= C e^{pi s(n/2+1)} via MVT of F=e^{pi s}/pi.
  Estimated 500-700 lines.  Next after that: S5 (chiTilde vs chiSh continuum), S2 (tip sum rule).

# ===== Run 5 (S3 far cells; normalisation check) =====
Commits on lean-fiveu-e6: f03f2aec (UpperE6Far), + UpperE6FarTilde.
## S3 far: DONE modulo one hypothesis for chiTilde
KEY DISCOVERY (changes the plan): the "b <= a s1 <= B" tail hypothesis of Run 4 is FALSE for chiTilde/chiSh far out (chi ~ sqrt(a/c), M_c' ~ c y,
a s1 ~ chi grows), and the exponential-decay route needs x-distance >= 1/2, false in the tip regime (chi~ <= xi*+1 for a<=2N).  The right
hypotheses are TIP-RELATIVE: with u(a)=s(a)-xi*,   (U) s1 <= B u/a  (all a>=1)   and   (L) s1 >= b u/a (a>=amin).
Then (no integrals, no exp-decay, pointwise + 1/k^2 sums):
  * right cells t>=a0 with s(a0)-xi* >= rho (x-xi*) (rho>1, theta=1-1/rho):  d=s-x >= theta u, x+s >= u, s1 <= B u/t
    => |g''| <= K/t^2, K=2Cs B^2/theta^2 + 2 C0 B/theta  (uses |f''|<=C/|x-y|^2+C/(x+y)^2, |f'|<=1/|x-y|+1/(x+y) = fpp_bound2, fp_bound2).
  * left cells t<=a1 with s(a1)-xi* <= (1-theta)(x-xi*): w=X=x-xi*: d>=theta X, x+s>=X, s1<=B X/t, same K.
  * cell remainder <= K/(6k^2) (cellR_far), sums <= K/(6(k0-1)) (sum_inv_sq_le).
  * (L) => u/a^b nondecreasing (mono_ratio) => growth_of_lower => separation with rho=(5/4)^b (a0=n+L+1/2 vs n+1/2), theta_L=1-(3/4)^b (a1=n-L-1/2 vs n-1/2),
    L=(n-1)/2 (so L+1/2<=n/2: matches mid_near).
UpperE6Far (all guards OK, lake build OK, ~400 lines): TailHyp, LowerHyp structures; fpp_bound2, fp_bound2, far_alg, gSecond_far (pointwise),
  scaleHyp_mono, cellR_far, sum_inv_sq_le, far_right_sum (summable + tsum bound), far_left_sum (Finset.Icc k0 k1), mono_ratio, growth_of_lower,
  s3_far (headline: Cr Cl absolute; n>=6, 2 amin<=n, x in cell n; right tsum <= KR/(6(n+L)), left sum_{k0..n-L-1} <= KL/(6(k0-1))).
UpperE6FarTilde: tailHyp_chiTilde (U for chiTilde from tilde_log_deriv).
NEAR+FAR TOTAL S3: |sum cellR| <= K(1/j + (1+log n)/n + n s1n^2 + s1n) [mid_near] + KR/(6n) + KL/(6(k0-1)); the left far error is 1/k0 where k0 = first
  index of the sum (tiny sites k<=K1 are handled separately, so need K1 >~ c/log c for the left error to be O(c^-1 log c); if K1 is smaller, the
  left sum must be split again using the doubling u(a)<= (a/n)^b u(n) from (L): sum_{a<n/2} (a/n)^{2b}/a^2 ~ n^{-1} if 2b>1: TODO, see below).
OPEN for chiTilde: LowerHyp (L).  Plan (not started):
  a<=2N (a>=a0): E1 clause |chi~'/chi_sh' -1|<=C(a^-2+c^-2/3 a^-4/3) <= 1/2 for a>=a0; xj1 = deriv chiSh = 1/Mc'(chiSh a) (chiSh_calculus);
    chiSh_sizes: a xj1 >= K^-1 eps_A, chi_sh-xi* <= 5/2 eps_A (a<=kTip c/4); taper_zeroth: |chi~-chi_sh| <= C lam(a^-4/3+c^-2/3 a^-2/3) <= C eps_A
    => a chi~' >= (1/(2K)) eps_A >= b (chi~-xi*), b = 1/(2K(5/2+C)).
  a>2N: chi~=chi_sh, need a/Mc'(y) >= b (y-xi*), a=Mc(y)+1/4: from ray_bounds (Mc'<=C c(1+y), Mc'>=C^-1 c(1+y) for y>=xi*+r0) and
    Mc(y) >= Mc(y0)+C^-1 c (y-y0)(1+y)/2 with y0=chi_sh(2N), Mc(y0)=2N-1/4, y0-xi*<=1 (case y<=2y0: Mc(y)>=2N-1/4 vs (y-xi*)(1+y)Cc b; case y>=2y0 integral).
    Needs Mc differentiable + FTC/MVT (API: deriv bounds only).  Estimated 300-400 lines.
## Goal 3: normalisation (S6/S8) -- bookkeeping, no statement issue found
E6 uses combAmp = 2 ||F_delta(iy)|| T^{-3/2} (UpperEstimates l.104, includes the factor 2) and the factor (1 + coshm1II - cos(2 pi u')).
uProf_potential: u e^{cL} = ||F_delta(iy)|| * B_D(x) * e^{-Theta(x)}.  So E6 <=> B_D e^{-Theta} = 2 T^{-3/2}(1+eps_tip)(cosh 2 pi eta_II - cos 2 pi u')(1+O(c^-1 log c)).
The hole gives: zeros squared (g=log (s a-x)^2): sum_{|m|<=M} g - int g = log(4 sin^2 pi vs) + O(1/M)   [lin_euler / zero_hole]
 pairs (eps'=eta_II/..): log((cosh 2 pi sqrt W - cos 2 pi vs)/(1-cos 2 pi vs))                 [hole_sum_asymp]
 product: 4 sin^2(pi vs)=2(1-cos 2 pi vs) => exp = 2 (cosh 2 pi sqrt W - cos 2 pi vs): the constant 2 IS the 2 of combAmp, nothing else may
 produce a factor 2.  Consistency check: W=0 gives u e^{cL} ~ ||F|| T^{-3/2}(1+eps_tip) * 2(1-cos 2 pi u') = combAmp(1+eps_tip)(1-cos 2 pi u') = E6 floor with coshm1II=0.
 So the remaining non-hole factor  exp(sum over outside-hole cells + smooth part + tip/boundary terms - Theta)  must equal T^{-3/2}(1+eps_tip)(1+O(c^-1 log c)) with NO extra constant;
 that is the content of S2 (tip sum rule) + S5 + S6-boundary (cell k=1 / [1/2,1] half-cell vs tip integral): to be checked there (the 1/2-cell mismatch between
 f(s_1)+2 sum_{k>=2} f(s_k) and thetaPot_split's 2 int_1^inf is exactly the S2 quantity).  W is vs=(s_n - x)/s1_n and u' = frac(aTilde): vs = -(aTilde - n) up to O(s2/s1^2...) cost (S7).
 Also 'cos(2 pi M_c + pi/2)' of the 2-sided clause: cos(2 pi vs) with vs=(M_c-n)+1/4 : -> 1 - cos(2pi u') <-> 1 + cos(2 pi Mc + pi/2)?? CHECK in S7: Mc(chiSh a)=a-1/4, so frac(aTilde)=frac(Mc+1/4), and
 -cos(2 pi Mc + pi/2) = sin(2 pi Mc) ≠ -cos(2 pi frac(Mc+1/4)) = -cos(2 pi Mc + pi/2) OK equal: cos(2 pi frac(aTilde)) = cos(2 pi (Mc+1/4)) = cos(2 pi Mc + pi/2). Consistent with the 2-sided clause.
## Goal 2 (smooth part h of realLogT): first brick DONE, assembly OPEN
UpperE6Smooth: combHt_deriv_bound (|combHDeriv z - 1/z| <= pi), combHt_second_bound (|combHSecond z + 1/z^2| <= CH absolute), via cosh t<=1+t^2,
 sinh t - t <= t^3/3 on [0,1] (guards OK).  These bound H(z)=log(tanh(pi z/2)/z): h_x(y)=H(|x-y|)+combH(x+y), so for y != x
 |h_x'| <= pi + 1/(x+y) <= pi+1/xi*, |h_x''| <= CH + C/(x+y)^2 <= CH + C/xi*^2 (x>=xi*).  [h' = realLogTDeriv - 1/(y-x), h'' = realLogTSecond + 1/(y-x)^2.]
 Assembly TODO (~200 lines): (i) lemma h_second_bound/h_deriv_bound in terms of realLogTSecond/Deriv (unfold, case y<x / y>x);
 (ii) cells k with s != x on the cell: cell_remainder-type bound |cellR_h| <= (C s1_max^2 + C s1/a)/12 (use `cell_remainder` with f=h_x; HasDerivAt of
 h_x∘s from realLogT_hasDerivAt and d/dy log|x-y| = 1/(y-x)); (iii) the (<=1) cell containing a* (s a*=x): h continuous at x (H(z)->log(pi/2),
 tanh w/w -> 1) + piecewise MVT => |h(s_k) - int_cell h∘s| <= 2 sup|h'| * s1_max; total over the 2M+1 hole cells O(M s1^2 + M s1/n + s1).

# ===== Run 6 (LowerHyp for chiTilde; S3 headline; h-part over the hole) =====
Commits on lean-fiveu-e6 (all `lake build` OK, guards OK, umbrella imports added, umbrella not built):
- UpperE6Low: `lower_small` (a in [amin,2N]: ratio clause of taper_deriv once a>=4Cd+1 gives chi~'>=xj1/2; chiSh_sizes a*xj1>=eps/K; taper_zeroth
  gives chi~-xi*<=(5/2+2Cz)eps), `mc_growth` (Mc(v)-Mc(u)>=C^-1 c(1+u)(v-u) from deriv>0 => differentiable, Convex.mul_sub_le_image_sub_of_le_deriv),
  `lower_large` (a>2N: chi~=chiSh near a, y0=chiSh(2N)<=y by minimality, y0-xi*>=K^-1 min 1 (nu0/kTip)^2 via epsA_ge so ray_bounds apply;
  D<=2: a>=2N>=nu0 c; D>2: two mc_growth steps through z=(y+y0)/2), headline `lowerHyp_chiTilde` : exists b amin c1, forall c>=c1, LowerHyp chiTilde chiTilde' b amin.
- UpperE6S3: `s3_chiTilde` (K amin c1; for c>=c1, x>xi*, n>=6, 2amin<=n, x in cell n): (1) mid_near bound K(1/j+(1+log n)/n+n s1n^2+s1n) for 1<=j<=L=(n-1)/2;
  (2) right tail summable, |tsum| <= K/n; (3) forall k0>=2, |sum_{k0..n-L-1} cellR| <= K/(k0-1).  NO left split was needed: TeX K1 = floor(N_split/2) ~ nu0 c/2, so
  k0=K1+1 gives O(1/c) directly from s3_far (the doubling split in Run 5 is moot; it would only give n^-2/3 k0^-1/3 anyway since f' s'' does not telescope better).
  Use with k0=K1+1 and n>=N_split-ish (then n-L-1 ~ n/2 >= K1 so the left sum is (nearly) empty/small; if n-L-1<k0 the Icc is empty).
- UpperE6HFun: hfun x y = realLogT x y - log|x-y| (= Hf|x-y|+combH(x+y), Hf z=combH z-log z), Dh, D2h, hfun_hasDerivAt (y!=x), dh_bounds
  (|Dh|<=pi+1/(x+y), |D2h|<=CH+C/(x+y)^2), Hf_lip, combH_lip, hfun_lip (Lipschitz pi+1/xi* ACROSS y=x, x>=xi*), hfun_ext (Lipschitz extension G on R via LipschitzOnWith.extend_real).
- UpperE6HHole: cellRG, lipG_continuous, GS_intervalIntegrable, s_lip_near, cellRG_lip (central cells), cellRG_outer (s!=x on cell: Peano, KA(s1n^2+s1n/n)),
  hole_identity (hole sum of G∘s = sum of cell remainders), headline `h_hole C0` : exists K, forall ScaleHyp, s>0, x>=xi*, n>=3, M+1/2<=n/2, x in cell n:
  exists G continuous, G=hfun x off x, IntervalIntegrable G∘s, |G(s n)+sum_{m=1}^M(G(s(n+m))+G(s(n-m))) - int_{n-M-1/2}^{n+M+1/2} G∘s| <= K(M s1n^2+M s1n/n+s1n).
  Also s_strictMono, int_hfun_eq (int hfun∘s = int G∘s on any [a,b]⊂[1,∞)), hfun_s_intervalIntegrable.
ASSEMBLY NOTE for the hole: realLogT x (s k) = log|x - s k| + hfun x (s k); at nodes with s k = x hfun is junk (0) while G(x) is the Lipschitz limit.  Nodes are assumed
 != x in the final theorem (zero_hole assumes cos(2 pi vs)!=1; additionally need s(n±1)!=x or treat via G with log|.| factor exact).  Then
 sum realLogT - int realLogT = (1/2)(zero_hole g-sum - int g) + (h_hole sum - int G∘s) where g=log((s-x)^2).  Constant: 1/2 * log(4 sin^2 pi vs) + log... see Goal 3 section.
NEXT: (a) glue lemma: hole total = zero_hole + h_hole + hole_sum_asymp (pairs) giving O(M s1^2+M s1/n+s1+ 1/M + K(1+log n)/n) with M=j=c/log c, s1n=O(1/c): total O(c^-1 log c);
 (b) S5 (not started; plan in Run 2 table: split at |a-a~|=2, f'-weighted); (c) S2, S6.

# ===== Run 7 (hole glue; S5 done; S2 plan) =====
Commits on lean-fiveu-e6 (all `lake build` OK, guards [propext, Classical.choice, Quot.sound], umbrella imports added, umbrella not built):
- UpperE6HoleGlue (`hole_glue`), UpperE6ShiftCalc (`int_abs_inv_le`, `int_abs_log_le`), UpperE6ShiftLog (`log_abs_sub_le`, `shift_pointwise`,
  `log_shift`), UpperE6S5Abs (`ae_ne_of_strictMono`, `s5_abstract`), UpperE6S5Curve (`slope_ge`, `curve_dist_cases`, `strictMonoOn_of_slope`,
  `intervalIntegrable_log_dist`, `intervalIntegrable_realLogT`, `s5_curves`), UpperE6S5Rate (`rhs_bound`), UpperE6S5Tilde (`tilde_ratio`, `s5_chiTilde`).

## Hole glue (goal 1) -- DONE: `UpperE6.hole_glue`
 F t := realLogT x (s t) = log|x - s t| + hfun x (s t) (identity by definition of hfun, at every point incl. nodes).  For C0>=0, c0>=1: exists K C n1 >= 0 s.t. for
 ScaleHyp s, WeightHyp w (C0), s>0 on [1,inf), x >= xiStar, n >= n1, 3 <= M, M+1/2 <= n/2, x in cell n (s(n-1/2) <= x <= s(n+1/2)), w n/s1 n^2 <= Wb <= c0, theta-hyps of
 hole_sum_asymp, cos(2 pi vs) != 1, (vs^2+W)/M <= 1/4  (vs=(s n-x)/s1 n, W = w n/s1 n^2):
   F∘s IntervalIntegrable on [n-M-1/2, n+M+1/2] and
   | 2(F n + sum_{m=1}^M (F(n+m)+F(n-m))) - 2∫ F∘s + [pair sum of hole_sum_asymp + log(1 + (w n/s1^2)/vs^2)] - (log 2 + log(cosh(2 pi sqrt W) - cos(2 pi vs))) |
     <= 12/M + K (1+log n)/n + K (M s1n^2 + M s1n/n + s1n) + C Wb/n + C sum_m (w|theta|..)/(s1n^2 m^2) + 8 ((vs^2+W)/M).
 Node coincidences: ONLY s_n = x (<=> cos(2 pi vs) = 1, since |vs|<=3/4) needs excluding: for m>=1 the nodes n±m lie outside cell n, so s(n±m) != x by strict
 monotonicity (node_ne).  Nothing else survives.  In the assembly (S8) use M = j = floor(c/log c), s1n = O(1/c), Wb=C: total error O(c^-1 log c)
 (12/M ~ log c/c; (1+log n)/n; M s1n^2 ~ 1/(c log c); C Wb/n; 8(...)/M).  The theta-sum is the S1h-vs-wSharp mismatch (N<k<=2N) and is 0 for k>2N / theta≡0.
 CONTINUITY STEP for the assembly (excluded points x = chiTilde_n, one per cell): both sides of E6 are continuous in x: u(x)e^{cL} is real-analytic in x, and the RHS
 combAmp(1+eps_tip)(1+coshm1II - cos(2 pi frac a~(x))) is continuous because cos(2 pi frac a~) = cos(2 pi a~) with a~(x) = chiTilde^{-1}(x) continuous.  The error
 bound is uniform in x, the excluded set is discrete, so non-strict inequalities / absolute-value bounds pass to the limit.  (Floor clause: 'u e^{cL} >= RHS' closed.)
 Combination of the three hole ingredients: 4 sin^2(pi vs) = 2(1 - cos 2 pi vs) => log(4 sin^2) + log((cosh-cos)/(1-cos)) = log 2 + log(cosh - cos)  [log_four_sin_sq];
 the constant 2 is combAmp's factor 2 (see Goal 3 normalisation above): CHECKED, nothing else may produce a factor 2.

## S5 (goal 2) -- DONE: `s5_chiTilde`
 Statement: P with nu0 <= kTip/10: exists K c1, forall c >= c1, x >= xiStar, a0 with nu0 c/4 <= a0 <= N_split:
    | ∫_{a0}^{2N} (realLogT x (chiTilde a) - realLogT x (chiSh a)) da | <= K log c / c.   (x need NOT be >= x_split; a0 = K1+1/2, K1 = N/2, is admissible.)
 Proof architecture (all generic except UpperE6S5Tilde):
  log_shift: P=p-x, Q=q-x, |P-Q| <= e m(a), |P| >= kappa m(a) min(|a-a~|, rho0), same for Q (zero a~') => ∫|log|P|-log|Q|| <= 4 r1 log(1+L/r1) + 2 r1 L/rho0 +
    2 r1(Lam+1+|log r1|) + 2 r2 (Lam+1+|log r2|), r1=2e/kappa, r2=3e/kappa, Lam=|log(kappa m0)|, m >= m0 (far part: 2 e m/|P| <= harmonic tail; window |a-a~|<r1:
    the two logs bounded separately).  Roots conditional (a~ in [a0,a1] -> p a~ = x) so x beyond the range is allowed.
  s5_abstract: f = realLogT x = log|x - .| + hfun x; hfun replaced by its Lipschitz extension G (agrees off {p_a = x}, null by strict monotonicity): + (pi + 1/xiStar) ∫|p-q|.
  curve_dist_cases: from slopes p1 >= kappa m on [a-rho0, a+rho0] gives a~ with kappa m min(|a-a~|,rho0) <= |s a - x| (cases: root in [a0-rho0, a1+rho0]; x above; x below).
  s5_curves: assembles; integrability of both potentials DERIVED (intervalIntegrable_log_dist + intervalIntegrable_realLogT), no integrability hypotheses.
  rhs_bound: e = Ce/c, m0 = A0/c, L <= Lm c, L <= 16 rho0, D <= 2e => RHS <= K log c / c.
  s5_chiTilde: m = deriv chiTilde, kappa = (2/3)e^{-C0} (ScaleHyp.s1_ratio on |xi - a| <= a/2; ratio clause of taper_deriv: xj1/2 <= chiTilde' <= 3/2 xj1 for
    a >= Cr, a<=2N, and chiTilde' = xj1 beyond 2N [tilde_ratio]), e = Ce/c, Ce = 2K Cz B1, B1 = 4/nu0 + (nu0/4)^(-1/3): |chiTilde - chiSh| <= Cz lam(a^-4/3 + c^-2/3 a^-2/3)
    <= e chiTilde' for a >= nu0 c/4 (rate_num), chiTilde' >= A0/c (rate_den, chiSh_sizes), D = 2e via FTC (chiTilde(2N) - chiTilde(a0) <= 2).  Index shift O(1/c): as predicted.
 NOTE for assembly: E6's comb sites for k <= K1 are chiTilde_k = chi'_k only up to the first site chi'_1 = chi1 (d-dependent); S5 is about the curves, unaffected.

## S2 (goal 3): precise statement plan (NOT implemented).  New module UpperE6TipSum, est 400-600 lines, split in 2 files.
 Notation: f_x = realLogT x; K := K1 = N/2 (N = Nsplit), sites s_1 = chi1 P c d (|d| <= D c^-4/3 log c), s_k = chiTilde_k (2<=k<=K);
 tip integral: Ttip(x) = ∫_{xi*}^{chiSh_1} 2 M_c'(y) f_x(y) dy = 2 ∫_{1/4}^{1} f_x(chiSh_a) da  (a = M_c(y)+1/4; chiSh_a for a in [1/4,1] by the same sInf def).
 STATEMENT (x >= x_split, c >= c1(P, D)):
   | [ f_x(s_1) + 2 sum_{k=2}^K f_x(s_k) ] - 2 ∫_{1/4}^{K+1/2} f_x(chiSh_a) da + (3/2) f_x(xi*) - epsTip c x |  <=  C c^-1.
 ("no extra constant" check) With f_x(y) = f_x(xi*) + f_x'(xi*)(y-xi*) + g_x(y):
   (a) constants: weights  1 + 2(K-1) = 2K-1  versus  2(K + 1/2 - 1/4) = 2K + 1/2: difference exactly -(3/2) f_x(xi*) = log T_{xi*}(x)^{-3/2}: this IS the T^{-3/2} of combAmp, and there is
       NO other constant (the 1/4 offset is M_c(chiSh_a) = a-1/4; the first zero is simple, hence weight 1).  Exact algebra.
   (b) linear: f_x'(xi*) = -pi/sinh(pi(x-xi*)) + pi/sinh(pi(x+xi*)) = -(pi/(2 sqrt2))(y^-2 - y^2)   [UpperA5Skeleton.sinh_tip_identity; realLogT_eq gives f = log|tanh tanh|];
       times  L_K := (s_1-xi*) + 2 sum_{k=2}^K (s_k - xi*) - 2∫_{1/4}^{K+1/2}(chiSh_a - xi*) da = -|a_1| lam/kappa_comb + O(c^-1)   (claim S2L).  Then f'(xi*) L_K =
       +(|a_1| lam/kappa)(pi/(2 sqrt2))(y^-2-y^2) + O(c^-1) = epsTip(x) + O(c^-1)  (def of epsTip, |a_1|lam/kappa = |a_1|/(beta c^{2/3}); same algebra as tip_exponent_eq, whose
       derivation shows -(|a_1|lam/kappa) d_y K(x,xi*) = epsTip - |a_1| lam/(kappa tau): the langerK has the extra 1/tau term, f_x does not: so here the tip factor is exactly epsTip, no
       Hadamard counterterm).  |f'(xi*)| = O(1) for x >= x_split.
       Proof of S2L: coordinate tauHat: tauHat(chiTilde_k) = lam airySite k = lam|a_k|/kappa (k<=K<=N: thetaCut = 1), tauHat(s_1) = lam(|a_1|+d)/kappa;
       psi := tauHat^{-1} - xi* with psi(t) = t + psi_2(t) (slope 1: tauHat'(xi*)=1, langerTau normalisation; CHECK tau-slope constant at implementation);
       linear part: lam[(|a_1|+d) + 2 sum_{k=2}^K |a_k|]/kappa - 2∫tauHat(chiSh_a)da = -lam |a_1|/kappa + lam d/kappa + [2 lam sum_{k<=K}|a_k|/kappa - 2 lam ∫(a-1/4)^{2/3}]
         + 2 lam ∫(Phi_a - sigmaHat(chiSh_a)) with: airyLinearMoment (UpperAiryMoment: O(K^{-1/3}) => lam K^{-1/3} = O(c^-1)), sigmaHat_site_error (UpperE1Sigma, 0<= sigmaHat - Phi <= C c^-2/3 a^-2/3 =>
         lam c^-2/3 K^{1/3} = O(c^-1)), and lam d/kappa = O(c^-2 log c).  psi_2 part: midpoint (cell_remainder / UpperE6Mid) with |psi_2''| bounded, sum of ∫|(psi_2∘tauHat∘chiSh)''| = O(lam).. CHECK
         (this is where TeX uses ∫|chiSh''| = O(lam): it gives O(lam)=c^-2/3 NOT c^-1 unless psi_2'' enters with an extra factor lam; verify at implementation: psi_2(t) = O(t^2), psi_2'' = O(1), (tau-hat∘chiSh)' = lam Phi'~lam a^-1/3
         => ∫ psi_2'' (t')^2 + psi_2' t'' ~ ∫ lam^2 a^-2/3 + lam^2 a^{2/3}... a^{-4/3} ~ lam^2 K^{1/3} = O(c^-1) fine).
   (c) remainder g_x (g_x(xi*)=g_x'(xi*)=0): (i) sites chiTilde_k vs chiSh_k: |g'| <= C(y-xi*) => sum_{k<=K} (lam k^{2/3})(lam)(k^-4/3 + c^-2/3 k^-2/3) <= C lam^2 (K^{1/3} + c^{-2/3} K) = O(c^-1)
       [taper_zeroth + chiSh_sizes]; (ii) midpoint remainder of g_x∘chiSh on cells k=2..K: sum <= (1/24)∫|(g∘chiSh)''| <= C lam^2 K^{1/3} = O(c^-1) (|g''|<=C, |g'|<=C(y-xi*), chiSh_sizes (a chi' ~ eps), |chi''| a <= K chi');
       needs x - y >= r0' > 0 for y <= chiTilde_K: from LowerHyp/lowerHyp_chiTilde (slope b(y-xi*)/a) x_split - chiTilde_K >= b' eps(N)/K'  (constant depending only on P) => |f_x''(y)| <= C(r0');
       (iii) tip cells: 2∫_{1/4}^{3/2} g(chiSh_a) da and g(s_1): both O(lam^2) (g(y) = O((y-xi*)^2)).
 Reusable: sinh_tip_identity, deriv_langerK_xiStar, tip_exponent_eq (UpperA5Skeleton: algebra of epsTip), airyLinearMoment (UpperAiryMoment), sigmaHat_site_error (UpperE1Sigma), taper_zeroth, chiSh_sizes,
   cell_remainder/midpoint machinery (UpperE6Mid, Asymptotics.MidpointRule), hfun/dh_bounds/combH_lip (UpperE6HFun/Smooth: f = log|tanh|+log|tanh| derivative bounds),
   thetaPot_split & integral_realLogT_eq (UpperE6Quant: tip integral as 2∫ f(chiSh_a) da via a = M_c(y)+1/4), lowerHyp_chiTilde (slope lower bound => separation).
 NOT reusable: tipShared_d (UpperTipSharedD) is (d) of cts:tip-shared for the E4 band (∫ W G H against the Airy kernel), UpperE2Tip.tip_bound (complex phiZeta version, only O(lam)), UpperTipMatch.tip_match (Langer-phase K vs S^{-3/2}).
   Paper I Upper/Comb/Tip (quantile_tip_bounds, siteRadius_asymptotic) gives exact (a-1/4)^{2/3} quantiles with constant 1: needed if the separation x_split - chiTilde_K must be sharper than K^-1 eps.
 Dependency: S2 sums k <= K1 with weights (1,2,...); S3 (s3_chiTilde with k0 = K1+1) handles k > K1 sites against ∫_{K1+1/2}^∞ f(chiTilde_a); S5 handles ∫_{K1+1/2}^{2N} (f(chiTilde)-f(chiSh)); thetaPot_split
   gives Theta = Ttip + 2∫_1^∞ f(chiSh_a) da.  Then log(BD e^{-Theta}) = -(3/2) f(xi*) + epsTip + [hole_glue: log 2 + log(cosh 2 pi eta_II - cos 2 pi vs)] + O(c^-1 log c)  [+ S1t tiny-site pair logs O(c^-1)].

## NEXT (precise)
 1. S1h/S1t glue already in floor_of_comparison; remaining analytic pieces: S2 (above), S6 boundary bookkeeping (cell k=1/2-cell vs tip integral is exactly S2), S7 (vs -> frac a~; cos(2 pi frac a~)=cos(2 pi Mc + pi/2)), S8 assembly with the continuity-in-x step.
 2. Assembly of S3 (s3_chiTilde, k0 = K1+1, n >= N_split) + hole_glue (M=j) + S5 + S2: choose L = (n-1)/2 in s3_chiTilde vs j in hole: the S3 near sum covers j<|m|<=L, hole_glue covers |m|<=M=j; consistent.
 3. combAmp normalisation: product of combAmp pieces already checked (Goal 3).

# ===== Run 8 (S2 tip sum rule) =====
## Paper verification of the two Run-7 items (TeX l.1034 checked: S2L moment statement matches; TeX route there is chi-coordinate with int|chi''|=O(lam), ours is tau-hat coordinate)
 1. tau-hat slope: tauHat' = tau'(1 + c^-1 Psi'(tau)), at tip 1 + O(1/c), NOT 1 (tau'(xi*)=1 exactly: hasDerivAt_langerTau_xiStar).  Harmless: never invert tau-hat; use
    f = f(xi*) + f'(xi*) tauHat + gt, gt := f - f(xi*) - f'(xi*) tauHat, whose derivs: gt' = f' - f'(xi*) T1, gt'' = f'' - f'(xi*) T2 with |T1-1|<=B(r+1/c), |T2|<=B (E0 (iii): |Psi'|,|Psi''|<=C
    uniformly on tau>0, so NO c^{1/3} loss; the crude WJet tauHat_jet2 weights c^-1 r^-2 would give |T2|<=c^{1/3}: do not use).  gt bounds: |gt|<=A(r^2+1/c), |gt'|<=A(r+1/c), |gt''|<=A.
 2. psi_2 midpoint accounting: (gt o chiSh)'' = gt'' xj1^2 + gt' xj2, |.| <= A K^2 lam^2 (k^{-2/3}) + A(r+1/c) K lam k^{-4/3} => sum_{k<=K} = O(lam^2 K^{1/3} + lam/c) = O(1/c) (K<=nu0 c).  No O(lam) loss.
 Tip piece in Y-FORM (thetaPot_split gives int_{xi*}^{chiSh_1} 2 Mc' f dy, NOT the a-form [1/4,1]; chiSh_calculus only for a>3/4, so a<1 substitution is unavailable):
   S2 statement used:  | [f(s_1) + 2 sum_{k=2}^K f(s_k)] - int_{Ioc xi* chiSh_1} 2 Mc' f - 2 int_1^{K+1/2} f(chiSh_a) da + (3/2) f(xi*) - epsTip c x | <= C/c.
   tip linear part: int 2Mc' tau = 2[Mc(Y)tau(Y) - (2/5) c k tau(Y)^{5/2}] - 2 int (dphi/2pi) tau'  (FTC on Mc*tau, N = k tau^{3/2} = cumulN_eq_kTip_mul_langerTau), Y-xi* <= 5 lam/2, |dphi|<=C sqrt r,
   result 2 lam (3/5)(3/4)^{5/3} + O(1/c) (= lam * int_{1/4}^1 Phi * 2: matches airyLinearMoment's int_{1/4}^{K+1/2}); tauHat - tau = O(1/c) times int|2Mc'| (bounded: UpperE2Tip.tip_bound domination).
## Done this run: UpperE6TipCell (cell_G, site_G, rpow_step, sum_rpow_neg_two_thirds), UpperE6TipChart (tau_c2, tauHat_tip_chart).

# ===== Run 9 (S2 DONE, S7 DONE; S8 assembly plan) =====
Commits on lean-fiveu-e6 (all `lake build` OK, guards [propext, Classical.choice, Quot.sound], umbrella imports added, umbrella not built):
- UpperE6TipFjet: `fjet_bounds r0` (F1 F2: for xiStar <= W, W + r0 <= x: HasDerivAt of realLogT x / realLogTDeriv x on Icc xiStar W, |realLogTSecond| <= F2, |realLogTDeriv x xiStar| <= F1),
  `tip_f1_eps` (realLogTDeriv x xiStar * (-(|a1| lam/kappa)) = epsTip c x; sinh_tip_identity + betaTip_mul_rpow).
- UpperE6TipClose: `chi1_close` (xiStar < chi1 d <= xiStar + Q lam for |d|<=1/100), `lam_inv_le` (c^-1 <= kTip^(2/3) lam), `lam_sq_le` (lam^2 <= kTip^(-4/3) c^-1), `integral_cells`.
- UpperE6TipSum: `tip_sum_core` (window form): hyps r0>0, c<=M K, 2<=K<=Nsplit, |d|<=1/100, |d|<=Dd c^(-1/3), x, Wt with Wt + r0 <= x, Wt <= xiStar+1, chiSh t <= Wt (t in [1,K+1/2]),
  chiTilde k <= Wt (k in Icc 2 K), chi1 d <= Wt  ==>  |S| <= C c^-1,
  S = [f(chi1 d) + 2 sum_{Icc 2 K} f(chiTilde k)] - int_{Ioc xiStar (chiSh 1)} 2 Mc' f - 2 int_1^{K+1/2} f(chiSh a) da + (3/2) f(xiStar) - epsTip c x,  f = realLogT x.
  Proof: f = f(xi*) + f'(xi*) tauHat + G (gtilde_bounds); constants cancel EXACTLY; tau-hat part = tip_linear_moment + tip_f1_eps; G part = tip_sites + O(lam^2 + 1/c) tip/first-cell terms.
- UpperE6TipRule: `tip_window` (R r0 c1: for R(K+1) <= Nsplit, x >= xsplit: Wt := xiStar + Qw lam (K+1)^(2/3) satisfies all window hyps and Wt + r0 <= x; uses chiSh_sizes + taper_zeroth at N:
  chiTilde_N - xi* >= lam N^(2/3)/(2 K0), R = (4 K0 Qw)^(3/2), r0 = (4K0)^-1 (nu0/(2kTip))^(2/3)); `tip_sum_rule` = S2 HEADLINE:
  forall M>=1 Dd>=0 exists R>=1 C c1, forall c>=c1, K>=2 with R*(K+1) <= Nsplit, c <= M*K, |d|<=1/100, |d|<=Dd c^(-1/3), x >= xsplit: |S| <= C c^-1.
  (maxHeartbeats 1000000 on tip_window only; 24 s.)
- UpperE6S7: `cos_frac_sub` (|cos(2 pi (a - floor a)) - cos(2 pi m + pi/2)| <= 2 pi |a - 1/4 - m|), `aTilde_spec` (c>=c1, x >= xsplit: 1 <= aTilde, chiTilde(aTilde x) = x, Nsplit <= aTilde x;
  via chiTilde_scaleHyp strict mono + continuity + tendsto atTop).
- UpperE6S7Mc: `mc_chiTilde` (a >= Nsplit => |Mc(chiTilde a) - (a - 1/4)| <= C/c; IVT between chiSh(a +- delta), delta = Cd/c).  With aTilde_spec: |Mc x - (aTilde x - 1/4)| <= C/c for x >= xsplit,
  hence |cos(2 pi frac aTilde) - cos(2 pi Mc x + pi/2)| <= 2 pi C/c (the form the E6 two-sided clause needs).

STATEMENT ISSUES / NOTES
 * S2 needs K with R(K+1) <= Nsplit for an R depending on P only (R ~ (4 K0 Qw)^(3/2)), NOT K = Nsplit/2: the separation x - chiTilde_K >= r0 > 0 is relative (K0 vs 5/2 constants in chiSh_sizes).
   In the assembly take K1 := floor(Nsplit/R) - 1 (>=2 for c large) and M := 2R/nu0 (so c <= M K1).  S3 (3) then gives O(1/(k0-1)) = O(R/(nu0 c)) with k0 = K1+1, still O(1/c).  S1t (tiny sites k <= K1) only gets smaller.
 * d: E6 supplies |d| <= D c^(-4/3) log c; tip_sum_rule needs |d| <= Dd c^(-1/3): take Dd = D (c^(-4/3) log c <= c^(-1/3) for c large).
 * E6 constants: floor constant C is chosen after P0 (before P, C_buf, d, D): all our constants depend on P only (via K0, Cz, Q, ...), fine.

# S8 ASSEMBLY PLAN (exact statements, in order)  [NOT started; est 1500-2500 lines, 6-10 modules]
 Fixed: P (UpperParams), c >= c1, d with |d| <= D c^-4/3 log c, x >= xsplit; N = Nsplit; a~ = aTilde x (aTilde_spec: chiTilde a~ = x, a~ >= N); n := round(a~) (so x in cell n: chiTilde(n-1/2) <= x <= chiTilde(n+1/2),
 by strict mono); n >= N >= 6, 2 amin <= n for c large; j := floor(c/log c) (3 <= j, j+1/2 <= n/2); K1 as above.
 Excluded set: x = chiTilde n (cos(2 pi vs) = 1) -- handled by continuity (Step G).
 A. uProf_potential (UpperE6Pot): u e^{cL} = ||F_delta(iy)|| r e^{-Theta(x)}, r = BD(x) >= 0 real.  [DONE]
 B. thetaPot_split (UpperE6Quant): Theta = Ttip + 2 int_{Ioi 1} f(chiSh a) da,  Ttip = int_{Ioc xi* (chiSh 1)} 2 Mc' f.  [DONE]
 C. log r:  r = T_{chi1}(x) prod_{k>=2} Q(chiTilde_k, eps'_k, x)  (BD def; blaschkePairQ).  NEED a lemma  `log_BD`:  log r = f(chi1) + sum'_{k>=2} log Q_k  with Q_k = real pair factor; for the FLOOR only the comparison
    r >= BDw(e) (bd_ge_comparison [DONE]) with e_k := widths of the comparison comb (e_k = eps_{II,k}); for the TWO-SIDED clause need both directions, i.e. e_k = eps'_k.
    Each log Q_k = 2 f(chiTilde_k) + log(1 + e_k'^2 / (x - chiTilde_k)^2 ...)-type correction (blaschkePairQ real-axis formula, UpperE6Euler/hole_sum_asymp use it).  [pair-factor formula: check blaschkePairQ_real in UpperE6Real/Euler]
 D. split the index set:  {1} | 2..K1 | K1+1..n-j-1 | hole |m|<=j | n+j+1..inf.
    D1. {1}+{2..K1}: tip_sum_rule (S2) [DONE]: f(chi1)+2 sum_{2..K1} f(chiTilde_k) = Ttip + 2 int_1^{K1+1/2} f(chiSh) - (3/2) f(xi*) + epsTip + O(1/c).
    D2. {K1+1..n-j-1}: s3_chiTilde (3) with k0 = K1+1, gives |sum cellR| <= K/K1; cellR x s k = f(s k) - int_{k-1/2}^{k+1/2} f(s a) da (check cellR def): so 2 sum_{K1+1}^{n-j-1} f(chiTilde_k) = 2 int_{K1+1/2}^{n-j-1/2} f(chiTilde_a) da + O(1/c).
        (the middle block j<|m|<=L=(n-1)/2 of s3_chiTilde (1) with M=j: K(1/j + (1+log n)/n + n s1n^2 + s1n) = O(log c / c) -- this covers n-L..n-j-1 and n+j+1..n+L; (3) covers K1+1..n-L-1.  NOTE the two ranges must be stitched: (3) up to n-L-1, (1) from j+1..L.)
    D3. hole: hole_glue (UpperE6HoleGlue) with M = j, Wb = w_n/s1n^2 <= c0:  2(F n + sum_{m<=j}(F(n+m)+F(n-m))) - 2 int_{n-j-1/2}^{n+j+1/2} F + pair sum + log(1+ (w_n/s1n^2)/vs^2) = log 2 + log(cosh(2 pi sqrt W) - cos(2 pi vs)) + O(log c / c),
        W = w_n/s1n^2, vs = (chiTilde n - x)/s1n.  The 'pair sum' and heights: need eps'_k = sqrt(w_k)/... relation; see hole_glue docstring (theta-hyps of hole_sum_asymp, the S1h-vs-wSharp mismatch (theta) is 0 for k>2N or theta == 0).
    D4. right tail k >= n+L+1: s3_chiTilde (2): summable, |tsum cellR| <= K/n;  sum_{k>=n+L+1} f(chiTilde_k) = int_{n+L+1/2}^inf f(chiTilde_a) da + O(1/n).
    D5. glue the integrals: 2 int_{K1+1/2}^inf f(chiTilde_a) da  (the three blocks of D2-D4 + the hole integral combine to exactly this)  and
        s5_chiTilde (S5): | int_{K1+1/2}^{2N} (f(chiTilde) - f(chiSh)) | <= K log c / c  (a0 = K1+1/2 >= nu0 c/4 needs K1 >= nu0 c /4 - 1/2: with K1 ~ N/R this FAILS for R > 4: S5 hypothesis is a0 >= nu0 c/4.
        => FIX NEEDED: either re-run s5_chiTilde with a0 >= nu0 c / (2R) (its proof uses a >= nu0 c/4 only through rate_num/rate_den constants B1 = 4/nu0 + (nu0/4)^(-1/3): replace 1/4 by 1/(2R) -- constants change, proof unchanged), or choose R <= 2 (not possible in general).  This is the FIRST thing to do in S8.
        For a > 2N chiTilde = chiSh exactly.
 E. total:  log(r e^{-Theta}) = [-(3/2) f(xi*) + epsTip] + log 2 + log(cosh(2 pi sqrt W) - cos(2 pi vs)) + O(c^-1 log c)  [+ S1t/S1h height-correction terms, see G'].
    exp: r e^{-Theta} = 2 T_{xi*}(x)^{-3/2} e^{epsTip} (cosh - cos)(1 + O(c^-1 log c)),  e^{epsTip} = (1+epsTip)(1 + O(c^{-4/3})) (|epsTip| <= C c^{-2/3}).
    combAmp = 2 ||F_delta(iy)|| T^{-3/2} (Goal 3 normalisation): u e^{cL} = combAmp (1+epsTip) (cosh(2 pi sqrt W) - cos(2 pi vs)) (1 + O(.)).
 F. phase: vs vs a~: NEW small lemma `vs_phase`: |cos(2 pi vs) - cos(2 pi a~)| <= C/c: x = chiTilde(a~), a~ in [n-1/2, n+1/2], Taylor of chiTilde at n with ScaleHyp.b2 (|s2| <= C0 s1/n):
    |vs + (a~ - n)| = |(chiTilde n - chiTilde a~)/s1n + (a~ - n)| <= C0 (a~-n)^2/(2n) <= C0/(8 n);  and n >= N >= nu0 c/2.  Then cos_frac_sub + mc_chiTilde/aTilde_spec: cos(2 pi vs) = cos(2 pi Mc x + pi/2) + O(1/c);
    for the floor: cos(2 pi (a~ - floor a~)) = cos(2 pi a~) exactly (cos_frac_sub's first step).
 G. heights: cosh(2 pi sqrt W) with W = pair weight at n  vs  1 + coshm1II P c x = 1 + Rdel/(1+epsTip) + Cbuf Rdel c^-1 log c: this is S1h (heights comparison eta_k^2 - eta_II,k^2 in [0, C c^-1 log c], k in (K1, N]) -- NOT IN TREE:
    needs  Ups_k = 1/(1+epsTip(chiTilde_k)) (1 + O(c^-4/3)), q_sub bound, R(chiTilde_k) vs R(chiSh_k), R lower bound, CIlin absolute.  This is the largest remaining analytic input after S8's glue; it also enters the FLOOR
    (monotone comparison needs eps'_k >= eps_{II,k}).  For k > N (continuum heights) eps'_k = eps_{II,k} exactly (design); for K1<k<=N the Cbuf term supplies the sign.
 H. continuity step (excluded x = chiTilde_n): both sides continuous in x (u e^{cL} real analytic on [xi*, inf); RHS: epsTip, coshm1II, Mc, cos(2 pi frac a~) = cos(2 pi a~) with a~ = chiTilde^{-1}(x) continuous
    (inverse of a continuous strictly increasing function: aTilde_spec + strictMono)); the error bound is uniform in x => passes to the limit on the discrete excluded set (closure of the complement).
 I. floor_of_comparison (UpperE6Floor) with X := combAmp-type RHS lower bound gives the floor clause with the same ingredients (only 'lower' direction of D3/D2/D4 needed: all two-sided here).
 ORDER OF WORK: (1) generalise s5_chiTilde to a0 >= nu0 c/(2R) [small]; (2) vs_phase [small]; (3) log_BD / pair-factor lemma (C) [medium; check UpperE6Euler/Real for the exact pair formula];
 (4) the stitching D2-D4 (cellR sums to integrals; ranges K1+1..n-L-1 | n-L..n-j-1 | hole | n+j+1..n+L | n+L+1..inf) [medium-large];
 (5) S1h heights (G) [large]; (6) assembly E + exp/log + normalisation [medium]; (7) continuity H [medium].

# ===== Run 10 (s5 generalised, vs_phase, pair-factor log, log_bdw; S1h analysed) =====
Commits on lean-fiveu-e6 (all `lake build` OK, guards [propext, Classical.choice, Quot.sound], umbrella imports added, umbrella not built):
- UpperE6S5Rate/S5Tilde: `rhs_bound` gets a window ratio parameter `(Λ) (hΛ : 0 ≤ Λ)` (hyp `a1 - a0 ≤ Λ ρ0`, was 16); `rate_num` gets `q`;
  `s5_chiTilde P hν (q) (hq : 0 < q)` : ∃ K c1, ... ∀ a0, ν0 c/q ≤ a0 → a0 ≤ N → |∫_{a0}^{2N} (realLogT x χ̃ - realLogT x χsh)| ≤ K log c / c.
  (old statement = q = 4; no other user.)  Use q = 2R for a0 = K1+1/2, K1 = floor(N/R)-1 (needs ν0 c/q <= K1+1/2: K1+1/2 >= N/R - 1/2 >= ν0 c/R - 3/2: take q = 2R and c large).
- UpperE6VsPhase: `vs_offset`, `vs_phase` (ScaleHyp s, n:ℕ, 2<=n, |a-n|<=1/2: |cos(2π (s n - s a)/s1 n) - cos(2π a)| <= π C0 (1+e^C0)/(2n)).
  With aTilde_spec (a~ = aTilde, χ̃ a~ = x, n = round a~) this is the 'vs -> a~' step F of the plan; cos(2π a~) = cos(2π frac a~) (cos_frac_sub) and mc_chiTilde give cos(2π Mc + π/2).
- UpperE6PairLog: `pairQ_log_corr` (x0>0 ⇒ ∃ C, ∀ χ≥0, x≥x0, x≠χ, |ε|<=1/8: Q>0 and |log Q(χ,ε,x) - 2 realLogT x χ - log(1+ε²/(x-χ)²)| <= C ε²) [+ helpers sinh_le_mul_cosh, log_sinh_corr].
- UpperE6LogBD: `prod_eq_exp_tsum`, `log_bdw` (x>chi1, |e_k|<=1/8, Q_k>0 all k, Summable log Q_k  ⇒  BDw e x = r real >0, log r = realLogT x chi1 + Σ' log Q_k).
  TODO small: Summable (log Q_k) from Summable e_k² + Summable realLogT x χ̃_k (the latter from Summable exp(-π χ̃_k): |log tanh a tanh b| <= C e^{-2 min}); Q_k>0 off nodes (pairQ_log_corr gives it for x≠χ̃_k, x>=ξ*).

## S1h analysis (goal 2) -- RESULT
* The LOWER half is ALREADY in the tree: `coshm1_ge_II` (UpperE6Height): coshm1II P c (χ̃ k) <= coshm1 P c k for N < 2k, k <= N (ν0<=ν*, Kδ>=Kmin(ν0), C_I>=2C_buf+8).  The floor needs only this
  (monotone comparison, `bd_ge_comparison`, with e_k := 0 for k <= N/2 -- K1' := floor(N/2) -- e_k := ε_II,k (k in (N/2,N]), e_k := ε'_k (k>N)).  So the floor does NOT need the heights for k in (K1, N/2]
  where K1 = floor(N/R)-1 of tip_sum_rule: K1 only enters the tip sum/real-log blocks D1-D5, which use zero widths.  The comparison comb has zero widths on k<=N/2, which is what the TeX does up to the O(c^-1) S1t error.
  Do NOT generalise coshm1_ge_II to N < R k: it would need Kδ >= Kmin(ν0/R), an extra hypothesis on P that the E6 quantifiers do not supply.  (The TeX statement 'K_1 = floor(N/2)' is the zero-width cut; it is independent of the tip-sum K1.)
* The `[0, ...]` lower end: the floor needs exactly ε_k >= ε_II,k (this lemma); nothing else.
* The UPPER half (`coshm1 k - coshm1II(χ̃ k) <= C c^-1 log c`, additive) is needed only by the TWO-SIDED clause and is NOT in the tree.  Plan (mirror of coshm1_ge_II, ~300 lines): Υ <= (1+η')/(1+ε) via `(1-u)e^{w} <= e^{u t'}` and
  e^{-ε} <= 1/(1+ε) (needs the two-sided Langer τ bound `airySite_two_sided` lower side: w <= u/(1-t)), Θ <= 1, |q_sub| <= Q c^-3 R, S1 <= C c^-1, S2 <= C c^-1 (S2 additive, not relative to R), R <= √2 -- all terms absorb into C c^-1 log c additively.
  Additive error is enough: the pair shifts are Σ_m C c^-1 log c/(n-N+m+1)².
* TeX check: `cts:regionII-floor` proof (constant_term_slit_strip.tex ~l.1031) states exactly this: lower floor from monotone comparison, 0 <= η_k²-η_II,k² <= C(C_I)c^-1 log c from the C_I vs C_buf buffer.
* S1t (heights <= tiny for k <= N/2 in the 2-sided clause): ε'_k² <= C λ³ from E1 (η² <= C λ k^{2/3}, 1/Mc' <= C λ k^{-1/3}); not started.

## Remaining S8 (updated)
 F2 WeightHyp: ALREADY PROVED (Run 10 notes were wrong): `weightHyp_wSharp` (UpperE6Weight) gives WeightHyp w w1 w2 C0 with w a = (etaSharp P c a * xj1 P0 c a)^2, etaSharp = arcosh(1+coshm1II(chiTilde a))/(2 pi) = eta_II;
 D2-D4 stitching; summability of log Q_k (above); exp/normalisation; continuity step H; floor_of_comparison.
 Pair-factor interface: log Q_k = 2 F_k + log(1 + e_k²/(x-χ̃_k)²) + O(e_k²); hole_glue's pair sum is log(1 + w(1+θ)/(s-x)²) with w=e² at the window (θ=0 if e_k² = w_k), and Σ_k e_k² = O(c^-1 log c) is needed for the O(e²) remainders (e_k = 0 for k<=N/2; ε_II,k ≈ η_II ℓ_k beyond: Σ ε² ≈ c^-1 ∫ η²/(1+x) dx).

# ===== Run 11 (log Q_k summability, S1h upper half, S1t, stitching D2-D4) =====
Commits on lean-fiveu-e6 (all `lake build` OK per module, guards [propext, Classical.choice, Quot.sound], umbrella imports added, umbrella not built):
- UpperE6LogSumm: `abs_combH_le`, `summable_realLogT_chiTilde` (Summable k => realLogT x (chiTilde (k+2)), x >= 0), `pairQ_summable`
  (x0>0, x>=x0, x != chiTilde(k+2) all k, |e_k|<=1/8, Summable e_k^2  =>  (all Q_k>0) and Summable (log Q_k)): the hypotheses hq, hs of `log_bdw`.
- UpperE6HeightUp: `upsilon_upper` (Upsilon <= (1+4 u t)/(1+eps) given tau >= lam s (1-t)), `height_alg_up`, `S12_upper` (S1,S2 <= A c^-1 log c on nu0 c/3<=k<=c),
  `coshm1_le_II` (same hyps as coshm1_ge_II): coshm1 P c k - coshm1II P c (chiTilde k) <= C * (c^(-1) * log c), N<2k, k<=N.  Together with coshm1_ge_II: 0 <= diff <= C c^-1 log c.
  UpperE6Height `site_inputs` gained a last conjunct: lam c * (|a_k|/kappa) * (1 - T0 c^-1) <= langerTau (chiTilde k) (only user is coshm1_ge_II/coshm1_le_II).
- UpperE6Tiny: `eta_nonneg`, `epsPrime_sq_le` (P0): ∃ K c1, ∀ Q over P0, c>=c1, 1<=k<=kTip c/4, M>=0, eta^2 <= M lam k^{2/3}  =>  epsPrime^2 <= K^2 M lam^3.  (epsPrime = eta * xj1 literally.)
  Use with E1's `eta^2 <= C lam k^{2/3}` (n0<k<=2N) and `eta^2<=lam` (k<=n0) taking M = max(C,1): S1t. Sum over k<=N: O(N lam^3)=O(c^-1).
- UpperE6Stitch: `cellF`, `sum_pairs`, `cells_range/Icc/right/left/tail`, `stitch_total` (abstract F, IntegrableOn F (Ici (k0-1/2))): exact identity gluing
  [k0..n-L-1] cellF + pairs (j,L] cellF + tail cellF + hole block (2(F n + sum_{m<=j}...) - 2 int_hole) to 2(sum_{[k0,n+L]} F + tsum tail F) - 2 int_{Ioi(k0-1/2)} F.
- UpperE6StitchTilde: `stitch_chiTilde` (s3_chiTilde inputs; F = realLogT x ∘ chiTilde, L=(n-1)/2, 1<=j<=L, 2<=k0, k0+L+1<=n, IntegrableOn F (Ici (k0-1/2))):
  |2(sum_{Icc k0 (n+L)} F + tsum_m F(n+L+1+m)) - 2 int_{Ioi(k0-1/2)} F - HOLE| <= 2K/(k0-1) + 2K(1/j + (1+log n)/n + n s1^2 + s1) + 2K/n, HOLE = left side of hole_glue (M=j) without pair sum.
- UpperE6HoleInst: `scaleHyp_mono`, `weightHyp_mono`, `hole_hyps` (common C0, c1: ScaleHyp for chiTilde and WeightHyp for w=(etaSharp xj1)^2, for every UpperParams over P0).

NEXT STEPS (S8 assembly)
 1. Instantiate hole_glue with s=chiTilde, s1=deriv chiTilde, w from hole_hyps, M=j (j = floor(c/log c); 3<=j, j+1/2<=n/2; Wb = w n / s1 n^2 <= c0: needs eta_II(chiTilde n)^2 xj1^2/s1^2 = bounded: s1 = chiTilde' ~ xj1*(1+..); c0 from E1 sizes),
    n1 <= n.  hole_glue's pair sum uses theta with e_k^2 = w(k)(1+theta(k)): theta = 0 for the comparison comb e_k = etaSharp xj1 (k>N/2.. check range), and theta for epsPrime.  Combine with stitch_chiTilde: |X + pairsum - G| <= B1 + B2.
    IntegrableOn F (Ici (K1+1/2)): F = realLogT x (chiSh) on Ioi 2N (thetaPot_split gives integrable on Ioi 1 for chiSh) and s5_chiTilde's integrability on [a0,2N] (check statement), union.
 2. Pair-factor outside the hole: Sum_k log(1+e_k^2/(x-chiTilde_k)^2) for |k-n|>j and the O(e_k^2) remainders of pairQ_log_corr: <= C Σ e_k^2 (|x-chi|>=s1 m/2 away from hole; far: >=1) = O(c^-1 log c); needs Σ e_k^2 bound (≈ c^-1 ∫ eta^2/(1+x)).
 3. tip block: tip_sum_rule for {1,2..K1} (log_bdw's realLogT x chi1 + first terms), s5_chiTilde (q=2R) for ∫_{K1+1/2}^{2N}, thetaPot_split; assemble log(r e^-Theta); exp; continuity (Step H); floor_of_comparison.
 4. summable e_k^2 for the comb used (needed by pairQ_summable): e_k = 0 (k <= N/2), etaSharp*xj1 k beyond (k>N: tail ~ exp decay via eta_II ~ e^{-..}? check) -- NOT YET DONE.

# ===== Run 12 (hole_stitch = hole_glue + stitch_chiTilde instantiated; weighted pair lemmas; log decomposition) =====
Commits on lean-fiveu-e6 (each module `lake build` OK, guards [propext, Classical.choice, Quot.sound], umbrella imports added, umbrella not built):
- UpperE6HoleSize: `mc_growth_up`, `s1_size` (P0 hν): ∃ A c1, c ≥ c1, a ≥ Nsplit ⇒ 0 < xj1 a, xj1/2 ≤ χ̃' a ≤ 3/2 xj1 a, χ̃' a ≤ A/c, a χ̃'(a)² ≤ A/c.
- UpperE6HoleAux: `log_le_two_sqrt`, `div_log_ge(_of)` (T ≤ c/log c for c ≥ 4T²+2), `floor_inv_le`, `log_div_anti`, `etaSharp_le` (P : UpperParams): c ≥ c1, x > ξ* ⇒ 0 ≤ arcosh(1+coshm1II P c x)/(2π) ≤ 2.
- UpperE6FInt: `realLogT_continuousAt`, `integrableOn_F` (abstract ScaleHyp s; pieces [a0,p] cont., [p,q] hole interval integrable, tail), `F_tail_integrable` (χ̃ = χsh beyond 2N + thetaPot_split).
- UpperE6HoleInst: renamed `scaleHyp_mono/weightHyp_mono` -> `scaleHyp_enlarge/weightHyp_enlarge` (name clash with UpperE6Far).
- UpperE6HoleStitch: defs `cmbW P c a := (etaSharp P c a * xj1 P0 c a)^2`, `holePair P c x n M`, `holeEuler P c x n`; theorem **`hole_stitch`** (GOAL 1 DONE):
  P : UpperParams, hν. ∃ K c1, ∀ c ≥ c1, x > ξ*, n:ℕ with Nsplit ≤ n, χ̃(n-1/2) ≤ x ≤ χ̃(n+1/2), cos(2π ς) ≠ 1 (ς = (χ̃ n - x)/χ̃' n),
  k0 ≥ 2, c/log c ≤ k0 - 1, k0 + (n-1)/2 + 1 ≤ n:
  |2(Σ_{Icc k0 (n+L)} F + Σ'_m F(n+L+1+m)) - 2∫_{Ioi(k0-1/2)} F + holePair P c x n ⌊c/log c⌋ - holeEuler P c x n| ≤ K log c / c,
  F = realLogT x ∘ χ̃, L = (n-1)/2; integrability of F is proved inside. Here the pair weights are e_k² = cmbW k exactly (θ = 0), j = ⌊c/log c⌋.
- UpperE6PairLog: **`pairQ_log_corr_w`**: |log Q - 2 realLogT x χ - log(1+ε²/(x-χ)²)| ≤ C ε²/(1+(x-χ)²) (x ≥ x0 > 0, χ ≥ 0, x ≠ χ, |ε| ≤ 1/8);
  `pairQ_log_corr` re-derived from it (same statement).
- UpperE6LogSumm: **`pairQ_summable_w`**: hypothesis Summable (k ↦ e(k+2)²/(1+(x-χ̃_{k+2})²)) instead of Summable e²; `pairQ_summable` re-derived.
- UpperE6LogSplit: `tsum_shift_split`, `sum_Icc_split`, **`log_comb_decomp`** (x0>0, x ≥ x0, x > chi1, |e_k| ≤ 1/8, weighted-summable widths, x ≠ χ̃_k, 1 ≤ K1 ≤ M):
  BDw e x = r > 0 and log r = f(χ1) + 2Σ_{Icc 2 K1}F_k + 2(Σ_{Icc (K1+1) M}F_k + Σ'_m F(M+1+m)) + Σ'_k (log Q_{k+2} - 2 F_{k+2}).

## KEY FINDING (statement issue in earlier plan): Σ e_k² DIVERGES for the true comb
 ε'_k = η_k/M_c'(χ^sh_k) with η_k -> η_∞ > 0 (R_δ(x) -> const as y(x) -> 1 for x -> ∞), M_c' ≍ c(1+x), x_k ≈ sqrt(2k/c):  ε'_k² ≍ 1/(c k), so Σ ε'_k² = ∞ (log divergent);
 the product B_D converges only because T_χ(x) -> 1 like e^{-πχ}.  So `pairQ_summable` (needs Summable e²) is NOT applicable to the comb; the plan's "Σ e_k² = O(c^-1 log c)" is false as stated.
 FIX DONE: weighted `pairQ_log_corr_w`/`pairQ_summable_w`/`log_comb_decomp` (weights 1/(1+(x-χ̃_k)²), valid for any x ≥ x0 > 0).
 What is needed instead (Goal 2 remainder) is   Σ_{k+2 ∉ [n-j, n+j]} e_k²/(1+(x-χ̃_k)²) ≤ K log c / c   (plus summability of the same weighted series, hypothesis of log_comb_decomp):
 e_k = 0 (k ≤ N/2), e_k² ≤ 4 xj1(k)² (η ≤ 2) beyond.  Estimate: near block 0<|m|, j<|m|<=n/2: χ̃_{n±m} - x ≥ κ s1(n)(|m|-1/2) (ScaleHyp: s1 varies by ≤ e^{C0} on |a-n| ≤ n/2) and xj1(n±m) ≤ C s1(n) ⇒ terms ≤ C/m², Σ_{m>j} ≤ C/j ≤ C log c/c;
 far block (k ≥ 2n, or k ≤ n/2): xj1(k)² ≲ 1/(c²(1+χ_k)²), |x-χ̃_k| ≳ χ_k, χ_k² ≳ k/c  (use `mc_growth`, `mc_growth_up`, ray_bounds as in s1_size) ⇒ Σ ≲ Σ 1/k² ≲ 1/n.
 The hole terms themselves of the series are exactly holePair (log(1+e²/d²) parts) + remainder ≤ C Σ_{|m|≤j} cmbW/(1+d²) ≤ C (2j+1) A²/c² · 4 = O(1/(c log c)) (cmbW ≤ 16 s1², s1 ≤ A/c).
## STATEMENT ISSUE 2 (θ mismatch, for the comb actually used)
 hole_stitch is for e_k² = cmbW(k) = (η_II(χ̃_k) xj1(k))² (θ = 0).  The floor needs e_k ≤ ε'_k (bd_ge_comparison) with ε'_k = η(coshm1 k) xj1(k)·(1/M_c'(χsh) literally), where for N < k the height is coshm1II(χ^sh_k) (NOT χ̃_k), so for N < k ≤ 2N,
 e_k = min(etaSharp xj1, ε'_k) or e_k = ε'_k has θ_k = e_k²/cmbW_k - 1 ≠ 0, |θ_k| ≲ |χ̃_k - χ^sh_k|·(d/dx log coshm1II) (E1: |χ̃-χsh| ≤ Cλ(a^{-4/3}+c^{-2/3}a^{-2/3})).  For k > 2N, χ̃ = χsh: θ = 0.
 => if the cell n lies in (N/2... 2N + j], `hole_stitch` must be generalised with θ (hole_glue already carries θ: extra term C Σ w|θ|/(s1² m²)).  If n > 2N + j: hole_stitch as is.  For the floor with the comparison comb e_k := etaSharp·xj1 (k in (N/2,N]) and ε'_k (k>N): ε'_k = η xj1 with η = etaSharp exactly iff k > 2N.
 Simplest route: take e_k := etaSharp P c k * xj1 (k > N/2) and PROVE e_k ≤ ε'_k: for k ≤ N this is coshm1_ge_II (coshm1II(χ̃_k) ≤ coshm1 k); for N < k ≤ 2N need coshm1II(χ̃_k) ≤ coshm1II(χsh_k) -- NOT TRUE in general; so instead generalise hole_stitch with a θ bound (|θ_k| ≤ Cθ λ-type) -- decide next run.
## Other
 * hole_stitch's c1 depends on P (Cbuf via etaSharp_le); that is fine (UniformEstBuf shell has C' after P).
 * `log_bdw`/`log_comb_decomp` need hq via pairQ_summable_w: requires x ≠ χ̃_k ∀k≥2 (hne), i.e. excluded points x = χ̃_k (continuity step H later).

## NEXT STEPS (exact), in order
 N1. `width_sum_out` (above) + Summable of the weighted series (hypothesis he2 of log_comb_decomp / pairQ_summable_w) for e = comb widths. Needs xj1 bound for N/2 < k < N too: s1_size is for a >= Nsplit; either re-run s1_size's argument with ν0/4 (replace N by ν0 c/4 in hlow) or use the E1 bound ε'_k ≤ Cλ.
 N2. θ-generalisation of hole_stitch (see Statement issue 2) OR proof that cmbW comb is ≤ ε' on the needed range.
 N3. Assembly: log r - Θ(x) where Θ = Ttip + 2∫_{Ioi 1} F_sh (thetaPot_split):
     log r = f(χ1) + 2Σ_{2..K1}F + [2Σ_{K1+1..n+L}F + 2Σ'tail] + Σ'(width corr)
     tip_sum_rule (K1 := ⌊N/R⌋-1; R from tip_sum_rule, need R*(K1+1) ≤ N, c ≤ M K1, |d| ≤ ...):  f(χ1)+2Σ_{2..K1}F = Ttip + 2∫_1^{K1+1/2}F_sh - 3/2 f(ξ*) + epsTip + O(1/c)
     s5_chiTilde q = 2R, a0 = K1+1/2: |∫_{a0}^{2N}(F - F_sh)| ≤ K log c/c;  F = F_sh beyond 2N (F_tail lemma identity);
     hole_stitch with k0 = K1+1: 2(Σ_{k0..n+L}F+Σ'tail) - 2∫_{Ioi(k0-1/2)}F = holeEuler - holePair + O(log c/c);
     width corrections = holePair + O(log c/c) [N1].
     => log r - Θ = -3/2 f(ξ*) + epsTip + holeEuler + O(log c/c)   (class: assembly of proved lemmas).
     Needs: ∫_{Ioi(K1+1/2)} F_sh = ∫_{Ioi 1} F_sh - ∫_1^{K1+1/2} F_sh (integrable: thetaPot_split), and Ioi(k0-1/2) split at 2N.
 N4. exponentiate: r e^{-Θ} = 2 T_{ξ*}^{-3/2} e^{epsTip}(cosh 2π√W - cos 2πς)(1+O(log c/c)); √W vs η_II: W = cmbW n/s1² = (η xj1/s1)², xj1/s1 = 1+O(n^-2+c^-2/3 n^-4/3) (taper_deriv ratio) so |√W - η_II| ≲ c^-1; cos 2πς vs cos(2π(ã - floor ã)) via `vs_phase`/`aTilde_spec`; normalisation `combAmp = 2‖F_δ(iy)‖T^{-3/2}`.
 N5. continuity step H (excluded x = χ̃_k), then `floor_of_comparison` (needs e_k ≥ 0, e_k ≤ ε'_k) and the two-sided clause (e = ε', needs S1h upper `coshm1_le_II` which is DONE (HeightUp) for the 0 ≤ η_k² - η_II² ≤ C log c/c / c term).

# ===== Run 13 (hole_stitch with theta; N1 out_sum; s1_size_low) =====
Commits on lean-fiveu-e6 (each module `lake build` OK, guards [propext, Classical.choice, Quot.sound], umbrella import for OutSum added, umbrella not built):
- UpperE6HoleStitch: **`hole_stitch` now carries θ** (N2 DONE): `∃ K Cθ c1, ∀ c ≥ c1, ∀ θ : ℝ → ℝ, ∀ x > ξ*, n ≥ Nsplit, cell, cos(2πς) ≠ 1,
  (∀ m ∈ Icc 1 ⌊c/log c⌋, 0 ≤ 1+θ(n+m) ∧ 0 ≤ 1+θ(n-m)), k0, ...: |2(Σ..+Σ'..) - 2∫ + holePair P c x n j θ - holeEuler P c x n| ≤ K T + Cθ * thetaCost P c n j θ`,
  T = log c / c, j = ⌊c/log c⌋.  holePair has pair weights `cmbW(n±m)*(1+θ(n±m))` for m ≥ 1 and the CENTER weight `cmbW n` (no θ at n!).
  thetaCost = Σ_{m ≤ j} (cmbW(n+m)|θ(n+m)| + cmbW(n-m)|θ(n-m)|)/(χ̃'(n)² m²).  (holePair/ holeEuler args changed: holePair has a θ argument.)
- UpperE6HoleSize: **`s1_size_low`** (same as s1_size with hypothesis `ν0 c/4 ≤ a` instead of `Nsplit ≤ a`); `s1_size` is now a corollary.
- UpperE6OutSum: `g_near_right/left` (s1(k)²/(s_k-x)² ≤ 4e^{4C0}/m², 1 ≤ m ≤ n/2), `g_far_right/left` (≤ B²/(θ²k²), k ≥ 3n/2 resp. amin ≤ k ≤ n/2; via `growth_of_lower`),
  `refl_sum(_aux)`, **`out_sum`** (N1 core, abstract ScaleHyp/TailHyp B/LowerHyp b amin, x>ξ*, n ≥ 6, 2amin ≤ n, cell, j ≥ 1):
  ∃ K ≥ 0: (∀ klow ≥ 2, amin ≤ klow, j+1 ≤ n: Σ_{k ∈ Icc klow (n-j-1)} s1 k²/(s k - x)² ≤ K(1/j + 1/(klow-1))) ∧ Summable (m ↦ s1(n+j+1+m)²/(s(n+j+1+m)-x)²) ∧ Σ' ≤ K(1/j+1/n).
  So with e_k² ≤ B' s1(k)² the width-correction remainder outside the hole is O(1/j + 1/klow) = O(log c/c)  (klow ≈ ν0 c/4).  Inputs for chiTilde: chiTilde_scaleHyp/hole_hyps (ScaleHyp), tailHyp_chiTilde (TailHyp), lowerHyp_chiTilde (LowerHyp b amin).

## DECISIONS (Run 13)
 * θ route taken as guided: comparison comb widths e_k² = cmbW k (1+θ_k); for k ≤ N: e_k = etaSharp·xj1 (θ=0) [floor, N/2 < k ≤ N, via coshm1_ge_II]; for k > N: e_k = ε'_k true widths, θ_k = ε'_k²/cmbW_k - 1 (cmbW > 0 by WeightHyp.pos of weightHyp_wSharp).
   θ = 0 for k > 2N.  Two-sided clause: e = ε' throughout, θ_k = ε'²/cmbW - 1 for k in (N/2,N] is (η_k² - η_II²)/η_II² ... only the ADDITIVE form is needed: cmbW|θ| = xj1²|η_k² - η_II²| ≤ xj1² C T (coshm1_le_II/ge_II; η² Lipschitz in coshm1: d(arcosh(1+r)²)/dr ≤ 2) , thetaCost ≤ Σ 4 C T s1² ... /(s1² m²)·(xj1/s1)² ≤ 8C T·Σ1/m² = O(T).
 * thetaCost estimate (NOT YET PROVED, shared-lemma candidate with E8): for N < k ≤ 2N: |ε'_k² - cmbW_k| ≤ C xj1(k)² T, i.e. |coshm1II(χsh_k) - coshm1II(χ̃_k)| ≤ C T  [|χ̃-χsh| ≤ Cλ(a^{-4/3}+c^{-2/3}a^{-2/3}) from E1, and a Lipschitz bound for coshm1II = R/(1+ε)+CbufRT in x: from hasDerivAt_logRdel (UpperE6Rder) and epsTip derivative, |d/dx| ≲ 1; then arcosh(1+r)² is 1/(2π²)-Lipschitz-ish].  Needed bound on thetaCost: Σ_m cmbW|θ|/(s1² m²) ≤ (sup_k (xj1/s1)² C T) Σ 1/m² ≤ 8 C T.
 * CENTER weight: holePair uses cmbW n at k = n.  If e_n² = cmbW n (1+θ_n) then |log(1+e_n²/d²) - log(1+cmbW n/d²)| ≤ 2|θ_n| (θ_n ≥ -1/2), so the assembly needs |θ_n| ≤ C T as well (same lemma).
 * Weighted tail: DONE in the strong form: out_sum bounds Σ e_k²/d_k² (unweighted by 1/(1+d²)) outside the hole, so the weighted summability of log_comb_decomp (he2) follows from Summable of the same terms (1/(1+d²) ≤ 1/d²) plus finitely many hole terms; and Σ_{k ≥ klow} no 'divergence of Σ e²' issue since out_sum's far blocks give 1/k².

## REMAINING FOR THE ASSEMBLY (exact statements, next run)
 N1b `width_corr` (glue lemma, ~200 lines): P, hν. ∃ K c1 Cq..., ∀ c ≥ c1, x > ξ*, n ≥ Nsplit in cell, j = ⌊c/log c⌋, klow with ν0 c/4 ≤ klow, 2 ≤ klow, amin ≤ klow (amin from lowerHyp_chiTilde), e : ℕ → ℝ with
     (E0) e k = 0 for k < klow,  (E1) e k² ≤ 4 xj1(k)² for k ≥ klow,  (E3) e k² = cmbW k (1+θ k) for n-j ≤ k ≤ n+j, with 1+θ ≥ 0 and |θ n| ≤ T, x ≠ χ̃_k ∀k:
     Summable (k ↦ e(k+2)²/(1+(x-χ̃_{k+2})²))  ∧  |Σ'_k (log Q_{k+2} - 2F_{k+2}) - holePair P c x n j θ| ≤ K T + (hole remainder: Cq Σ_hole e²/(1+d²) ≤ Cq (2j+1) 16 (A/c)² = O(1/(c log c))) + 2|θ n|.
   Proof plan: (log Q - 2F) = log(1+e²/d²) + R, |R| ≤ Cq e²/(1+d²) (pairQ_log_corr_w, needs x ≥ x0 = ξ*/… >0, |e| ≤ 1/8 [e ≤ 2 xj1 ≤ 4 s1 ≤ 4A/c]); split tsum_shift_split at M=n+j; outside parts: |τ_k| ≤ (1+Cq) e²/d² ≤ (1+Cq)·16 s1²/d² (s1_size_low: xj1 ≤ 2 s1), sum by out_sum (left block Icc klow (n-j-1), right block Ici (n+j+1)); hole block: Finset.sum over Icc (n-j) (n+j) = f n + Σ_{m=1}^{j} (f(n+m) + f(n-m)) (reindex) matches holePair.
 N3 assembly (statement): log r - Θ(x) = -(3/2) f(ξ*) + epsTip c x + holeEuler P c x n + O(T), from log_comb_decomp (K1 := ⌊N/R⌋ - 1, M := n + (n-1)/2), tip_sum_rule, s5_chiTilde (q=2R), thetaPot_split, hole_stitch (k0 = K1+1), width_corr.  Note the floor of integrals: ∫_{Ioi(k0-1/2)} F = ∫_{[k0-1/2,2N]} F + ∫_{Ioi 2N} F with F = F_sh beyond 2N (F_tail_integrable / integrableOn_F pieces) and Θ = Ttip + 2∫_{Ioi 1} F_sh (thetaPot_split).
 N4 exponentiate: r e^{-Θ} = 2 T_{ξ*}(x)^{-3/2} e^{epsTip}(cosh 2π√W - cos 2πς)(1+O(T)); W = cmbW n/s1²; √W vs η_II: (xj1/s1) = 1+O(n^-2+c^-2/3 n^-4/3) (taper_deriv) ⇒ |√W - etaSharp| ≲ 1/c; cos 2πς vs cos 2π(ã - floor ã) via vs_phase/aTilde_spec.
 N5 continuity (excluded x = χ̃_k) + floor_of_comparison + two-sided clause.

## Run 13, later commits
- UpperE6HoleIdx: `hole_reindex` (Σ_{Icc (n-j)(n+j)} f = f n + Σ_{m∈Icc 1 j}(f(n+m)+f(n-m)), j ≤ n), `Icc_split3`, `tau_split`
  (Σ'τ(k+2) = Σ_{Icc klow (n-j-1)}τ + Σ_{Icc (n-j)(n+j)}τ + Σ'_m τ(n+j+1+m), hz : ∀ k, 2 ≤ k → k < klow → τ k = 0), `log_ratio_close`, `tau_pt`.
- UpperE6OutSum: `out_sum` now has the explicit constant `outK C0 B b` (uniform in c).
- UpperE6WidthCorr: **`width_corr`** (N1b DONE): P, hν ⇒ ∃ K c1, ∀ c ≥ c1, x > ξ*, n ≥ Nsplit in cell n, e : ℕ → ℝ, θ : ℝ → ℝ with
  (E0) e k = 0 for k < Nsplit/2+1 (nat div), (E1) e k² ≤ 4 xj1(k)² for k ≥ Nsplit/2+1, (E3) e k² = cmbW P c k (1+θ k) for n-j ≤ k ≤ n+j (j = ⌊c/log c⌋₊), |θ n| ≤ 1/2, hne : ∀ k, x ≠ χ̃_{k+2}:
  Summable (k ↦ e(k+2)²/(1+(x-χ̃_{k+2})²))  ∧  |Σ'_k (log Q_{k+2} - 2 realLogT x χ̃_{k+2}) - holePair P c x n j θ| ≤ K T + 2|θ n|.
  (Inputs: out_sum, s1_size_low, hole_hyps/tailHyp_chiTilde/lowerHyp_chiTilde, pairQ_log_corr_w.)  Note: for the floor, (E0) cut is Nsplit/2+1, matching 'e_k := 0 for k ≤ N/2'.
- UpperE6HoleStitch: `hole_stitch` now also concludes `IntegrableOn (t ↦ realLogT x (χ̃ t)) (Ici (k0-1/2))` as first conjunct.

## N3 (log_assembly): exact statement and plan for next run
 theorem log_assembly (P : UpperParams) (hν) (Dd ≥ 0): ∃ K Cθ c1, ∀ c ≥ c1, ∀ d, |d| ≤ 1/100 → |d| ≤ Dd c^(-1/3) → ∀ x ≥ xsplit P c, ∀ n ≥ Nsplit in cell n (χ̃(n-1/2) ≤ x ≤ χ̃(n+1/2)),
   cos(2π ς) ≠ 1, ∀ e θ (hyps E0 E1 E3 of width_corr, θ n bound, 0 ≤ 1+θ(n±m) for m ∈ Icc 1 j, hne):
   ∃ r > 0, BDw P c d e x = r ∧ |log r - thetaPot P c x - (-(3/2) realLogT x ξ* + epsTip c x + holeEuler P c x n)| ≤ K T + 2|θ n| + Cθ * thetaCost P c n j θ.
 Proof (all ingredients in tree):
  * CIRCULARITY: `tip_sum_rule` quantifies M before R, but we need M ≥ 2R'/ν0 (c ≤ M K1).  So do NOT use tip_sum_rule: obtain R r0 from `tip_window` (independent of M), set R' := max R 4, M := max 1 (2R'/ν0),
    then `tip_sum_core P hν M hM Dd r0 hDd hr0` (as the proof of tip_sum_rule: hwin gives Wt with K ≤ N, Wt + r0 ≤ x, chi1 d ≤ Wt (so chi1 d < x for log_comb_decomp), then hcore).
  * K1 := ⌊N/R'⌋ - 1 (nat), 2 ≤ K1 and R(K1+1) ≤ N (R'(K1+1) ≤ N), c ≤ M K1, a0 := K1 + 1/2 ≥ ν0 c/(2R') (s5_chiTilde q = 2R'), c/log c ≤ K1 (k0 = K1+1 in hole_stitch), k0 + (n-1)/2 + 1 ≤ n (needs R' ≥ 4, n ≥ 8).
  * log_comb_decomp (x0 = ξ*, e, K1, M := n + (n-1)/2; he2 from width_corr; |e k| ≤ 1/8 as in width_corr's proof [e ≤ 4A/c]) ⇒ log r = f(χ1) + 2Σ_{2..K1}F + 2(Σ_{K1+1..M}F + Σ'F(M+1+m)) + Σ'(log Q - 2F); the tail cast ((M+1+m : ℕ):ℝ) = ((n+(n-1)/2+1 : ℕ):ℝ) + m.
  * integrals: Θ = Ttip + 2∫_{Ioi 1}F_sh (thetaPot_split); ∫_{Ioi 1}F_sh = ∫_1^{a0}F_sh + ∫_{Ioi a0}F_sh; ∫_{Ioi a0}F = ∫_{a0}^{2N}F + ∫_{Ioi 2N}F (F integrable: hole_stitch's new conjunct, and F = F_sh on Ioi 2N since χ̃ = χsh there, F_tail_integrable);
    ∫_{a0}^{2N}(F - F_sh) = ∫F - ∫F_sh (both integrable on [a0,2N]: F by hole_stitch, F_sh by thetaPot_split) and |.| ≤ K log c/c (s5_chiTilde).
  * combine: log r - Θ = [tip block = Ttip + 2∫_1^{a0}F_sh - 3/2 f(ξ*) + epsTip + O(1/c)] + [2Σ_{K1+1..M}F + 2Σ'tail = 2∫_{Ioi a0}F - holePair + holeEuler + O(T) + Cθ thetaCost (hole_stitch)] + [Σ'(log Q-2F) = holePair + O(T) + 2|θn| (width_corr)] - Θ.
 N4/N5 unchanged (see earlier in Run 12 list).  Also still to prove for the comb used: thetaCost ≤ C T and |θ_n| ≤ C T (θ-size lemma, see DECISIONS; shared with E8), plus the (E1) hypothesis e² ≤ 4 xj1² (from etaSharp_le for e = etaSharp·xj1, resp. η ≤ 2 for ε').

# ===== Run 14 (N3 log_assembly DONE; theta-size DONE; N4 exponentiation DONE) =====
Commits on lean-fiveu-e6 (each module `lake build` OK with axiom guards [propext, Classical.choice, Quot.sound]; umbrella imports added, umbrella NOT built):
- UpperE6AsmIdx: `k1_params` (K1 = floor(N/R') - 1 arithmetic: 2 <= K1, R'(K1+1) <= N, c <= M K1, nu0 c/(2R') <= K1+1/2, K1+1/2 <= N, c/log c <= K1, 4(K1+1) <= N).
- UpperE6LogAssembly: `int_tail_diff`, `int_Ioi_split`, **`log_assembly`** (N3): P hν Dd hDd ⇒ ∃ K Cθ c1, ∀ c d x ≥ xsplit, n ≥ N in cell, cos(2πς) ≠ 1, e θ with (E0)(E1)(E3), |θ n| ≤ 1/2, 0 ≤ 1+θ(n±m), hne:
  ∃ r > 0, BDw P c d e x = r ∧ |log r - thetaPot - (-(3/2) realLogT x ξ* + epsTip c x + holeEuler P c x n)| ≤ K T + 2|θ n| + Cθ thetaCost.
  Uses `tip_window` + `tip_sum_core` (circularity avoided: R' = max R 4, M = max 1 (2R'/ν0)), log_comb_decomp, thetaPot_split, s5_chiTilde (q = 2R'), hole_stitch (k0 = K1+1), width_corr. |e k| <= 1/8 derived inside (c >= 32A+1).
- UpperE6ThetaSize: `thetaOf P c e a := e ⌊a⌋₊²/cmbW a - 1`; `sum_Icc1_inv_sq_le2`, `epsTip_le_lam` (ε_tip ≤ Q λ for x ≥ ξ*+ρ0), `epsTip_le_one_far`, `etaSharp_sq_lower` (η♯² ≥ w0 for a ≥ N: xsplit_ge + coshm1II_lower + arcosh_sq_ge), `cmbW_pos` (a ≥ ν0c/4),
  **`theta_size`**: from the ADDITIVE hypothesis |e_k² - cmbW_k| ≤ η T xj1(k)² on the window [n-j,n+j] (n ≥ N): (E3) e_k² = cmbW_k(1+θ_k), 1+θ ≥ 0, |θ_n| ≤ (1/w0) η T, thetaCost ≤ 16 e^{2C0} η T.
- UpperE6FloorComb: `floorComb P c k` (0 for k < N/2+1; etaSharp·xj1 for N/2 < k ≤ N; epsPrime for k > N), `epsPrime_eq` (= eta·xj1), `eta_far`, **`floorComb_close`** ((E0), (E1) e² ≤ 4xj1², additive closeness ≤ Cη T xj1² for all k > N/2 via high_close on (N,2N], eta = etaSharp beyond 2N),
  **`floorComb_theta`**: K, ∀ n ≥ N: (E3), 1+θ ≥ 0 on window, |θ_n| ≤ 1/2, |θ_n| ≤ K T, thetaCost ≤ K T  (θ = thetaOf (floorComb)).  => the θ-size lemma and the e² ≤ 4 xj1² hypothesis for the FLOOR comb are done.
- UpperE6RatioSharp: `tilde_ratio_sharp` (a ≥ N ⇒ 0 < xj1 ∧ |χ̃'/xj1 - 1| ≤ Cr/c).
- UpperE6ExpAux: `TXi_pos_exp` (exp(-(3/2) realLogT x ξ*) = TXi x^(-3/2)), `exp_div_one_add_le`, `abs_cosh_sub_cosh_le`.
- UpperE6HoleB: **`hole_bracket`**: x ≥ xsplit, x = χ̃ a, |a-n| ≤ 1/2, n ≥ N ⇒ |(cosh(2π√W) - cos 2πς) - (1 + coshm1II P c x - cos(2π(a-⌊a⌋)))| ≤ K/c  (tilde_ratio_sharp, coshm1II_lip over the cell, vs_phase).
- UpperE6ExpAssembly: `lam_sq_le`, **`exp_assembly`** (N4): |L - (-(3/2) f* + eps + holeEuler)| ≤ ε ≤ 1 ⇒ 0 < e^L ∧ |e^L/(2 TXi x^(-3/2)(1+epsTip)) - (1 + coshm1II P c x - cos(2π(a-⌊a⌋)))| ≤ K (T + ε).
- UpperE6PhaseMc: `phase_mc` (cos(2π frac a) = cos(2π Mc(χ̃ a) + π/2) + O(1/c), a ≥ N).

## What N5 still needs (exact), in order
 5a. FLOOR clause assembly (all ingredients now exist): for x ≥ xsplit not a node: a := aTilde (aTilde_spec: χ̃ a = x, a ≥ N), n := round a (|a-n| ≤ 1/2; cell from monotonicity; n ≥ N since a ≥ N and N ∈ ℕ), e := floorComb, θ := thetaOf (floorComb);
     log_assembly (hyps from floorComb_close/floorComb_theta; hne: x ≠ χ̃_k; cos(2πς) ≠ 1 is needed by hole_stitch: x = χ̃ n excluded, i.e. a ≠ n) ⇒ r_cmp; exp_assembly with ε = K T ⇒ R ≥ B_t - K' T,
     B_t ≥ coshm1II(x) ≥ y1 (UpperE8.coshm1II_lower) ⇒ R ≥ B_t (1 - K'' T);  floor_of_comparison with X := combAmp-type: ‖F‖·X where X = 2 TXi^{-3/2}(1+eps) B_t (1 - K'' T)·... ; needs e_k ≥ 0 (floorComb ≥ 0: etaSharp ≥ 0, xj1 > 0, eta ≥ 0) and e_k ≤ epsPrime (k ≤ N/2: 0 ≤ ε'; N/2<k≤N: coshm1_ge_II (P-conditions νs, Km, CI ≥ 2Cbuf+8: these are R.ok P); k>N equality) and h0/h8 for epsPrime (see issue 3).
 5b. Nodes x = χ̃_k (cos(2πς)=1 or hne fails): continuity in x of both sides (u e^{cL} analytic; RHS continuous via aTilde continuity) and closedness of the error bound.
 5c. TWO-SIDED clause: needs e = epsPrime for ALL k ≥ 2, i.e. width_corr with (E0) replaced by a small-k bound: Σ_{k < N/2+1} e_k²/(x-χ̃_k)² ≤ C/c.  NOT in the tree.  Plan: x ≥ xsplit gives d_k = x - χ̃_k ≥ x - χ̃_{N/2} ≥ r'>0 (taper_zeroth/chiSh_sizes), ε'_k² = η_k² xj1(k)² with η_k ≤ 2 (tip/mid heights), Σ_{k ≤ N/2} xj1(k)² = O(c^{-4/3} N^{1/3}) = O(1/c) (xj1(k) ≈ c^{-2/3}k^{-1/3}; chiSh_sizes gives χsh_k - ξ* ≥ λk^{2/3}/K and Mc' ≳ c sqrt(x-ξ*)).  Then use the full-range closeness |ε'_k² - cmbW_k| ≤ C T xj1² for k > N/2 (coshm1_le_II/ge_II + arcosh_sq_lip, high_close) — floorComb_close's proof gives it for k ≥ N/2+1 with e = epsPrime verbatim (replace the k ≤ N branch by arcosh_sq_lip on [coshm1_ge_II, coshm1_le_II]).
 5d. UniformEstBuf shell, `e6 : E6`.

## STATEMENT ISSUES found in Run 14
 1. **Floor constant uniformity.** E6's floor constant C is chosen after P0 only (UniformEstBuf: ∃ C before ∀ P with P.toCutoffParams = P0).  All S8 lemmas (hole_stitch, width_corr, log_assembly, theta_size, floorComb_*, exp_assembly) are stated ∃ K c1 AFTER P : UpperParams, so K a priori depends on Cbuf, CI, n0.  The proofs only use P through c1 (etaSharp_le's bound η♯ ≤ 2 is absolute; hole_hyps/tailHyp/lowerHyp/s1_size_low/tilde_ratio_sharp/high_close constants depend on P0 only, Cbuf only enters `Cbuf (c^-1 log c) ≤ 1/4` thresholds) so each statement can be restated as `∃ K (Cθ), ∀ P, P.toCutoffParams = P0 → ∃ c1, ...` by moving the K-extraction before P (mechanical: split every `obtain ⟨K.., c1, ..⟩ := foo P` into `foo P0` plus a P-dependent c1).  This restatement is REQUIRED before 5d for the floor clause (C independent of C_buf, C_I, n_0); the two-sided clause may keep C' = C'(P).
 2. `floor_of_comparison`/`uProf_potential`/`bd_ge_comparison` carry h0 : ∀ k, 0 ≤ epsPrime, h8 : ∀ k, epsPrime ≤ 1/8 including k = 0, 1 (junk indices; only e(j+2) enters BDw).  Restate with `∀ k ≥ 2` (bdw_real_mono's proof only uses j+2) or prove for all k (epsPrime 0 = eta 0 / deriv Mc (chiSh 0): check chiSh 0).
 3. The (E0) cut `Nsplit/2 + 1` is nat division; the floor comb needs `e_k ≤ epsPrime` also for k in (N/2, N] where coshm1_ge_II needs `N < 2k` — consistent (k ≥ N/2+1 ⇒ 2k ≥ N+1 > N since N/2*2 ≥ N-1).
 4. log_assembly takes `hne : ∀ k, x ≠ χ̃_{k+2}` and `cos(2πς) ≠ 1`; nodes are handled only by the continuity step 5b.

# ===== Run 15 (uniform S8 statements; Issue 2; floor_point 5a DONE) =====
Commits on lean-fiveu-e6 (every module `lake build` OK; guards [propext, Classical.choice, Quot.sound]; umbrella imports added for HighUnif, FloorLe, FloorPt; umbrella NOT built):
- Issue 1 DONE (in place, same names, no parallel copies except high_close_unif): `hole_stitch`, `width_corr`, `log_assembly` (Dd stays before K), `etaSharp_sq_lower`, `theta_size`,
  `floorComb_close`, `floorComb_theta`, `hole_bracket`, `exp_assembly` now read `(P0 : CutoffParams) (hν : P0.ν0 ≤ kTip/10) : ∃ K.., ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1, ...`
  (K/Cθ/Kn/Kθ/Cη/Ke chosen from P0-only lemmas; P enters only c1 via etaSharp_le, ell_le_eps, Kδ/n0/Cbuf thresholds).  Pattern: obtains with P0, `refine ⟨K, .., fun P hP => ?_⟩; subst hP; obtain c1's`.
  `cmbW_pos`, `eta_far`, `etaSharp_le` keep the P-form (only a threshold c1).
- NEW UpperE6HighUnif: `high_close_unif` = `UpperE8.high_close` with `∃ C` before P (C = 72 Km Cz/ν0, P0-only); verbatim copy of the E8 proof because UpperE8* is not editable here.
  TODO for the E8 owner: restate `UpperE8.high_close` in place with C before P, then delete UpperE6HighUnif and use theirs in floorComb_close.
- Issue 2 DONE: `bdw_real_mono`, `bd_ge_comparison`, `uProf_eq`, `uProf_potential`, `floor_of_comparison`: h0/hee/h8/he0/hele now `∀ k, 2 ≤ k → ...`.
- UpperE6FloorLe: `floorComb_le_eps` (k ≥ 1: 0 ≤ floorComb ≤ epsPrime), hypothesis `hge` = coshm1_ge_II's conclusion (∃ c1 ...) at the given P.
- UpperE6FloorPt: **`floor_point`** (5a): ∃ C ≥ 0 (P0 only), ∀ P (P.toCutoffParams = P0), hge, hw8 (∃ c1, ∀ k ≥ 2, epsPrime ≤ 1/8), ∀ D > 0, ∃ c0, ∀ c ≥ c0, |d| ≤ D c^(-4/3) log c, x ≥ xsplit,
  (hne: ∀ k, x ≠ χ̃_{k+2}), (hcos: ∀ n ≥ N in the cell of x, cos 2πς ≠ 1) → uProf e^{cL} ≥ combAmp (1+epsTip)(1+coshm1II-cos 2π(ã-⌊ã⌋))(1 - C c⁻¹ log c).
  (Dd := 1 in log_assembly; |d| ≤ c^(-1/3) ≤ 1/100 for c ≥ 10^6, c ≥ 4D².)
- Renames requested by lead: ExpAssembly `lam_sq_le_inv`, PairLog `sinh_le_mul_cosh_pl`.

## What is still needed (exact), in order
 5b. NODES for the floor clause.  floor_point holds off the countable set Ex = {χ̃_{k+2}} ∪ {x : ∃ n ≥ N, cos 2πς_n(x) = 1} (ς_n affine in x with slope -1/χ̃'(n) ≠ 0, χ̃' n > 0 by tilde_ratio_sharp (0 < xj1, ratio 1 + O(1/c))).
   Plan: Ex countable ⇒ dense complement (`Set.Countable.dense_compl`, Mathlib Topology/Algebra/Module/Cardinality) ⇒ x_m ↓ x node, x_m ∉ Ex, pass to the limit with `ge_of_tendsto`.
   Needs continuity of BOTH sides on Ici xsplit:
   * LHS: x ↦ uProf P c d x e^{c L x}: continuous on ℝ from `UpperE5.h0Vir_stripContinuation P hc d hδ0 hδ1(<1/10) hw` (hS.cont : ContinuousOn (h0Vir) {|Im| ≤ 1/2}, compose with ofReal, take .re).  NOT yet written.
   * RHS: combAmp = 2‖F_δ(i y(x))‖ TXi^(-3/2): ‖F_δ(iy(x))‖ = ‖EeExt δ x‖ exp(Re ΔΦ_δ x) (OuterS3Ext.EeExt_modulus_identity), EeExt analytic on the strip (differentiableOn_EeExt, δ<1/10); need ΔΦ_δ continuity on ℝ (look for differentiableOn DeltaPhi in OuterS3Ext) and continuity of TXi (tanh product), yOfX, epsTip (y^-2 - y^2, y ∈ (0,1) on x>ξ*),
     coshm1II on Ici(ξ*+ρ) (from coshm1II_lip: Lipschitz ⇒ continuous; hypotheses hδ0 hδ1 hCb hA), and x ↦ cos(2π ã(x)) with ã continuous (inverse of the continuous strictly monotone χ̃ on [N,∞); `continuousAt_of_monotoneOn_of_image_mem_nhds` or the OrderIso route; aTilde_spec gives χ̃ ã = x).
   The same combAmp/epsTip/coshm1II/ã continuity is needed for the two-sided clause (division by combAmp(1+eps), which is positive: TXi>0, ‖F‖>0 from EeExt_real_pos).
 5c. TWO-SIDED clause: unchanged from Run 14 (small-k width bound Σ_{k ≤ N/2} ε'_k²/(x-χ̃_k)² = O(1/c); e = epsPrime; θ via high_close_unif on (N,2N] and coshm1_le_II/ge_II on (N/2,N]; width_corr variant without (E0)); C' may depend on P.
 5d. UniformEstBuf shell: R := ⟨min νs ν_*, Km, 8, n0min⟩ (hge from coshm1_ge_II needs P.ν0 ≤ νs, Km P.ν0 ≤ P.Kδ, 2Cbuf+8 ≤ CI), hw8 from E1 (`e1` : E1 gives ε' ≤ 1/8 under R.ok: see UpperE2Final's hw'), `floor_point` with D-dependent c0, then closure over Ex.
 Statement caveat: ParamRange.ok gives `R.ok P → ...`; hw8 (E1) needs its own r_* ≤ r0 — the shell's ∃ r0 ∀ rs must take r0 := E1's r0 (min with others).

# ===== Run 16 (5b node closure DONE; 5d floor shell DONE) =====
Commits on lean-fiveu-e6 (each module `lake build` OK, guards [propext, Classical.choice, Quot.sound]; umbrella imports added, umbrella NOT built):
- merge of session branch + `UpperE6HighUnif` DELETED; `floorComb_close` uses `UpperE8.high_close` (C before P).
- UpperE6NodeAux: `ge_of_countable_exc` (g ≤ f off a countable set + both ContinuousOn (Ici a) ⇒ everywhere), `aTilde_continuousOn`
  (monotone surjective extension of ã to ℝ, `Monotone.continuous_of_surjective`), `excSet P c` (nodes χ̃_{k+2} ∪ {χ̃_n - m χ̃'_n}),
  `excSet_countable`, `cos_ne_one_of_not_exc` (needs deriv χ̃ n ≠ 0).
- UpperE6NodeCont: `yOfX_continuous`, `combAmp_continuousOn` (Ioi ξ*, via HAdm.cont of fDelta at i·y ∈ closure halfDisc \ singPts, TXi = y²),
  `epsTip_continuousOn` (Ioi ξ*), `coshm1II_continuousOn` (Ici (ξ*+ρ), Lipschitz from `coshm1II_lip`).  (Re ΔΦ continuity was NOT needed.)
- UpperE6FloorAll: **`floor_clause`**: ∃ C ≥ 1 (P0 only), ∀ P hge hw8 D, ∃ c0, ∀ c ≥ c0 d x ≥ xsplit: floor (no hne/hcos).
  (uProf_continuous + the pieces above; constant enlarged to max C 1 using nonnegativity of the amplitude.)
- UpperE6Shell: **`e6_floor_shell`**: the floor conjunct of E6 in the exact UniformEstBuf shell (without C'): R := ⟨min (min ν0max(E1) νs) (kTip/10),
  max Kmin(E1) Km, max CIlin(E1) 8, n0min(E1)⟩, hw8 from `UpperE1.e1` (D = 1, d = 0), hge from `coshm1_ge_II`.

## What is still needed (exact), in order
 5c. TWO-SIDED clause (C' = C'(P) allowed).  At a non-node x ≥ xsplit: `uProf_potential` gives u e^{cL} = ‖F‖ r e^{-Θ}, BD = BDw epsPrime (all k ≥ 2),
   so need `log_assembly` for e := epsPrime, θ := thetaOf epsPrime, WITHOUT hypothesis (E0).  Then `exp_assembly` (ε = K T + ...) ⇒
   |u e^{cL}/(combAmp (1+epsTip)) - (1 + coshm1II - cos 2π frac ã)| ≤ K(T+ε) (divide by ‖F‖·2TXi^{-3/2}(1+eps), which is G of floor_point), then `phase_mc`
   (|cos 2π frac a - cos(2π Mc(χ̃ a)+π/2)| ≤ K/c, a = ã x, χ̃ ã = x).
   Pieces missing:
   (i) width_corr / log_assembly with (E0) replaced.  E0 enters width_corr only in `he8` (|e k| ≤ 1/8 for k < klow) and `hz` (τ k = 0 for 2 ≤ k < klow, feeding `tau_split`).
       Plan: hypothesis `∀ k, 2 ≤ k → k < klow → |e k| ≤ 1/8` plus `hsm : Σ_{k ∈ Icc 2 (klow-1)} e_k²/(1+(x-χ̃_k)²) ≤ S` and `∀ 2 ≤ k < klow, 1 ≤ ... x - χ̃_k ≥ r'`
       (then |τ_k| ≤ (|log(1+e²/d²)| ≤ e²/d²) + Cq e²/(1+d²) ≤ (1/r'² + Cq) f_k); conclusion gets `+ C_S S`.  New lemma `tau_split'` with a leading block
       Σ_{Icc 2 (klow-1)} τ (apply `tau_split` to τ' k := if k < klow then 0 else τ k, then subtract the finite block; `Summable.tsum_sub`, `tsum_eq_sum`).
       Do it in place (floorComb has e = 0 there, S = 0) so the floor path keeps compiling.
   (ii) small-k sum: S = Σ_{2 ≤ k ≤ N/2} ε'_k²/(1+(x-χ̃_k)²) ≤ C/c: ε'_k = η_k xj1(k) (`epsPrime_eq`), η_k² ≤ C λ k^{2/3} (E1, k > n0; η² ≤ λ for k ≤ n0),
       xj1(k) ≤ A' c^{-2/3} k^{-1/3} (`s1_size_low` is for k ≥ ν0 c/4 only; small k: chiSh_sizes + tilde derivative bounds — CHECK for a lemma, else new),
       Σ_{k ≤ N/2} λ c^{-4/3} ≈ N λ c^{-4/3} = O(1/c).  And x - χ̃_k ≥ r' > 0 for k ≤ N/2, x ≥ xsplit (χ̃_N - χ̃_{N/2} ≥ r': chiSh_sizes lower bound χsh_k - ξ* ≥ λ k^{2/3}/K).
   (iii) the comb data for e = epsPrime on all k > N/2: (E1) ε'² ≤ 4 xj1², additive closeness |ε'_k² - cmbW_k| ≤ C T xj1² ((N,2N] `UpperE8.high_close`, beyond 2N η = etaSharp
       `eta_far`; (N/2, N]: `coshm1_ge_II` + `coshm1_le_II` (C depends on P) + `arcosh_sq_lip`, as `floorComb_close`'s N/2<k≤N branch with epsPrime in place of etaSharp·xj1),
       then `theta_size` (E3, 1+θ ≥ 0, |θ_n| ≤ 1/2 and ≤ K T, thetaCost ≤ K T) = `floorComb_theta` verbatim with e = epsPrime.
   (iv) node closure of the two-sided clause: closed condition |u e^{cL}/(combAmp(1+eps)) - (1+coshm1II-cos(2π Mc x+π/2))| ≤ C'T; continuity of x ↦ Mc P0 c x on Ici xsplit
       is the only new piece (Mc differentiable? look in UpperE1Mc); denominators combAmp(1+eps) > 0; reuse `ge_of_countable_exc` twice (≤ and ≥), excSet unchanged.
   (v) combine: UniformEstBuf with C' chosen after P (C'(P) from coshm1_le_II), `e6 : E6`; then `e6_final`.
 4. E5Tail from the upper half of the two-sided clause (constant may depend on c), `e5_final`, `membership_of_tail` — untouched.
Class notes: all of the above is proved Lean; nothing is assumed beyond E1 (`UpperE1.e1`) and package theorems already in the tree.

# ===== Run 17 (5c DONE: two-sided clause, e6 : E6, E5Tail, membership_final) =====
Commits on lean-fiveu-e6 (each module `lake build` OK, guards [propext, Classical.choice, Quot.sound]; umbrella imports added, umbrella NOT built):
- width_corr / log_assembly generalised IN PLACE: hypotheses `|e k| ≤ 1/8` for k < N/2+1 and S1 = Σ_{Icc 2 (N/2)} e²/d² ≤ S, S2 = Σ e²/(1+d²) ≤ S;
  conclusion `+ Kq * S` (extra output constant Kq).  `tau_split'` in HoleIdx.  floor_point/FloorAll/Shell recompiled (S = 0).
- UpperE6SmallK: `small_gap` (χ̃_N − χ̃_a ≥ rg for 1 ≤ a ≤ N/2, via growth_of_lower + chiTilde_mono + xsplit_ge), `small_sum`
  (∀ Ce, P: given E1 clauses η² ≤ Ce λ k^{2/3} (n0<k≤2N), η² ≤ λ (k ≤ n0): x−χ̃_k ≥ rg and both weighted sums ≤ (1+Ce)Ks/c).
- UpperE6EpsComb: `comb_theta` (θ-size for arbitrary e with window closeness, K0·Cη·T), `epsPrime_close` (∃ νs Km, ∀ P in range: Cη = Cη(P),
  (E1) ε'² ≤ 4 xj1² and |ε'² − cmbW| ≤ Cη T xj1² for k > N/2; needs η<1/4 as hypothesis).
- UpperE6TwoPt: `combAmp_pos`, `epsW` (ε' with slots k<2 zeroed), `BDw_epsW`, **`two_sided_point`** (non-node, C' = C'(P, Ce); E1 height data as hypothesis).
- UpperE6TwoAll: **`two_sided_clause`** (node closure, `ge_of_countable_exc` twice, `continuousOn_Mc`).
- UpperE6Final: **`e6 : E6`** (range min(...), floor from floor_clause, C' after P from two_sided_clause, E1 data from `UpperE1.e1` at d = 0).
- UpperE6TailAmp: `combAmp_decay` (combAmp δ x ≤ A e^{-2πx}, x ≥ ξ*+r; phiF_closed).  UpperE6Tail: `e5tail_of_e6 : E6 → E5Tail`
  (range cut to ν0 ≤ k_tip/10), `e5_of_e6`, `membership_of_e6`, **`membership_final`** (= A3 from UpperE1.e1, UpperE2.e2, UpperE6.e6; UniformEst).
Remaining: none on E6.  Umbrella not built.  `e5_final` as a standalone name does not exist; `e5_of_e6 UpperE1.e1 UpperE2.e2 UpperE6.e6 : E5` is available.
