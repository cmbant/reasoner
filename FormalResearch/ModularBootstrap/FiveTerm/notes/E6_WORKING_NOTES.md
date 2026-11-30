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
