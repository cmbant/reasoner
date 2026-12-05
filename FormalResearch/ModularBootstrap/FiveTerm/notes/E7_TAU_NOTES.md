> Historical working notes (run logs of the FIVE-U/FIVE-W lanes). Declarations named here as Virasoro statements may have been retired since; `../FIVEW_DESIGN.md` records what is current.

> **Lead (2026-12-01):** for `TauChartCont` use the rectangular logarithmic contour route in `TAUCHARTCONT_ROUTE.md` (replaces C2-C4 of the Run 6 plan below).

# E7 piece F_tau (branch lean-fiveu-e7tau) -- notes

## RUN 6 BLOCK
DONE (commits 7bbd4d4e, ac9cf880; all axiom-clean, modules build):
 * FiveTerm/UpperE7TauChartCongr.lean: pieceReg_congr_window (PieceReg transfers across equality off Bad7 on the window, c>=c0, under the PieceReg hyps;
   proof: B finite closed => F' =^f F near x).
 * FiveTerm/UpperE7TauChartAssembly.lean: tauCoreChart_of_kernel_cont : TauChartKernel -> TauChartCont -> TauCoreChart.  Window facts used: Bad7 contains
   sites m in [2,N] only; sites m in (N,2N] strictly right of xsplit by chiTilde_gap; all sites in (xi*, xi*+rho] (chiTilde_mono, chiTilde_window with
   nu0 <= kTip/3 (2rho/5)^{3/2}); positivity of dslope tau, dslope tauHat at (site, x) and (chi1, x) from tauHat_ratio_tip (base point a, window [lo, xi*+rho]).
   Radius r = min(rK, rC, rho, rg); nu_* = min(nuK, nuC, kTip/16, rho^2/24, kTip/3 (2rho/5)^{3/2}).
 * FiveTerm/UpperE7ChartDslopeJoint.lean: contDiffOn_dslope_joint : f C^{m+1} on open convex U => (x,y) |-> dslope f y x is C^m on UxU (Hadamard integral).
 * FiveTerm/UpperE7ChartD4.lean: psiDelta_smooth: ContDiffOn R top (psiDelta delta) on (-tau0,tau0) and |iteratedDeriv n psiDelta| <= cauchyConst C tau0 n
   on |tau|<tau0/2^n, uniform in delta in (0,1/4) (Cauchy n times on E0(ii) holomorphic extension).
 So E7 chain: tauCoreChart_of_kernel_cont + tauChartKernel_reg + tauChartCont_reg  => TauCoreChart => e7_of_tauCoreChart.

## TauChartKernel: what is left (plan, ~600-900 lines; psiDelta smoothness near tau=0 is now available)
 Needed regularity was MISCOUNTED in Run 5: pieceReg_FK shows the pattern.  pieceL_hasDerivAt needs the kernel Psi(x,y)=chartKer jointly C^2 on (0,oo)^2 and
 the bound of the derivative pieceL(d_x Psi) uses pieceL_bound on d_x Psi(x,.), i.e. C^2 in y of d_x Psi with |d_y d_xPsi|,|d_y^2 d_x Psi| <= Cg: so Psi is C^3 jointly,
 hence dslope tauHat jointly C^3, hence tauHat in C^4 (contDiffOn_dslope_joint with m=3).  tauHat = tau + c^-1 psiDelta o tau: C^4 on |tau|<tau0/16 fine (psiDelta_smooth).
 STEPS
 K1 (cutoff, ~120 l): pieceL only sees g on [xi*-small, Y_c] (sites, chi1, xi*, deriv at xi*, integral on (xi*,Y_c], Y_c-xi*<=pieceYc_le small).  pieceL_hasDerivAt wants
    Psi in C^2 on ALL (0,oo)^2, so use Psi~(x,y)=chi(x) chi(y) chartKer with chi smooth bump =1 on [xi*-rho',xi*+rho'], supp in the tau-window (|tau|<tau0/16)
    (Real.smoothTransition / exists_contDiff_zero_one_nhds...).  pieceL P c d (Psi~ x) = pieceL P c d (chartKer x) for x in window (need Y_c<=xi*+rho' and sites<=xi*+rho':
    already used in the Assembly file).  Alternatively state pieceL_hasDerivAt/pieceL_bound with kernels defined on a nbhd only (re-prove, ~150 l): not recommended.
 K2 (C^3 joint of chartKer on U x U, U=(xi*-rho',xi*+rho'), ~120 l): tauHat in C^4(U); dslope tau, dslope tauHat jointly C^3 (contDiffOn_dslope_joint, U convex open);
    positive on UxU for c>=c0 (strictly increasing tau, tauHat there: tauHat_deriv_quarter_unif or tauHat_ratio_tip positivity) => log is C^3.
 K3 (UNIFORM-in-c bounds, the real work, ~350 l): pieceL_bound needs Cg with |d_y g|,|d_y^2 g|<=Cg and (for the derivative) |d_y^j d_x g|<=Cg (j=1,2), uniform in c.  g=log dslope tau - log dslope tauHat,
    tauHat=tau+eps H, eps=1/c, H=psiDelta o tau, |H^{(j)}|<=M (j<=4, from psiDelta_smooth + tau jets on compact).  Cheapest route: Hadamard integral derivative formulas
    d_x^a d_y^b dslope F = int_0^1 (1-t)^a t^b F^{(a+b+1)}(x+t(y-x)) dt (|.|<= sup|F^{(a+b+1)}|, a+b<=3) -- prove by induction using hasDerivAt_hadInt-style differentiation under the integral
    (Special/LangerHadamard.lean has hadInt with weights w; extend to joint x,y), then log chain rule: derivatives of log S up to order 3 are polynomials in (d^alpha S)/S with
    S>=1/4 (slope lower bound).  Constants only O(1) (g itself is O(eps) but the Euler-Maclaurin gain 1/c from pieceL_bound is all that is needed).
    Alternative for K3: use norm_iteratedFDeriv_comp_le (Faa di Bruno) for log o S on the compact UxU -- bounds on iteratedFDeriv of S=dslope F needs the same integral formula.
 K4 (assembly, ~100 l): copy pieceReg_FK (UpperE7PieceFKReg.lean) with Theta=Psi~(c) ; value: pieceL_bound; derivative: pieceL_hasDerivAt + pieceL_bound on d_xPsi~; G=pieceL(Psi~ x), D=pieceL(d_xPsi~).
    The kernel depends on (P,c): hypotheses of pieceL_hasDerivAt/pieceL_bound are per c with explicit c1 thresholds, so uniformity only enters through Cg (K3) and the window rho'.
 Class: all proved statements, no new inputs.  Risk: K3 is the bulk; psiDelta far zone (tau>tau0/16, i.e. y up to xi*+1) is avoided by the cutoff (K1), which is why tau-window smallness (rho') matters.

## TauChartCont: precise proof plan (not started; ~900-1300 lines)
 Statement: PieceReg (rate 1/c) of tauChartCont = tauChartPot + [int_{xi*}^{Y_c} 2 Mc' g_x - 3/2 g_x(xi*) - (|a_1| lam/kappa) g_x'(xi*)], g_x=chartKer.
 Ingredients and Lean lemmas needed:
 C1 (Mc vs cumulN, ~80 l): Mc = c*cumulN + dphi/(2 pi) (UpperDesign.Mc, def).  cumulN(xi*+r)=kTip r^{3/2}(1+O(r)) (Langer.cumulN_tip_expansion) and the Langer chart
    (kTip^{-1} cumulN)^{2/3} = tau (Langer.lean ~l.416: |(cumulN/kTip)^{2/3} - r - pi r^2/(30 sqrt2)| <= 2 r^3; the exact identity is cumulN(x)=kTip tau(x)^{3/2}: find/prove tau_three_halves).
    So Mc o tauHat^{-1}(T) = c kTip (tau o tauHat^{-1}(T))^{3/2} + dphi o ../(2pi); with tauHat = tau + Psi(tau)/c and dphi(x)=3 pi kTip sqrt(tau) Psi(tau) (psiDelta def, tau>0):
    Mc = c kTip tau^{3/2} + (3/2) kTip tau^{1/2} Psi(tau) = kTip[(tau+Psi/c)^{3/2} c - (3/2)... ] i.e. Mc = c kTip tauHat^{3/2} + O(Psi^2 tau^{-1/2}/c): Taylor of s^{3/2}.
    Exact: E(T)=Mc(tauHat^{-1}T)-c kTip... leading E ~ (3 kTip/8) Psi^2/(c T^{1/2}) as in Run 5 numerics.
 C2 (the PV identity, ~250 l): PV int_0^oo T^{-1/2}/(T0 - T) dT = 0 for T0>0 (Hilbert transform of T^{-1/2} on T>0 vanishes; =pi cot(pi/2)... Beta-function/contour; Lean: substitute T=s^2,
    PV int_0^oo 2/(T0 - s^2) ds = 0 by partial fractions 1/(a-s)+1/(a+s) over (0,oo) = log|(a+s)/(a-s)| -> 0).  Gives that the Psi(0)^2 term of the leading power drops; remainder
    is Psi(tau)^2-Psi(0)^2 = O(tau), integrable against T^{-1/2}, with the (x-dependent) singular kernel handled by dslope smoothness (C^1-in-x bound by dslope_ratio style).
 C3 (tip layer |tau|<~1/c, ~350 l): Mc(xi*)=0 but (tauHat/lam)^{3/2}(xi*) = O(c^{-1/2}) (Psi(0)!=0): lobeTerm + (4/3) u_+^{3/2} alone is c^{-1/2} (derivative c^{1/2}) and cancels
    against the continuum Theta by tau_potential_closed (UpperE7PieceTau): -Theta+lobe = c L - Re DeltaPhi + 3 pi kTip m^{1/2} Psi.  Needs Cauchy/analytic estimate of DeltaPhi on the
    holomorphic extension near xi* (psiHol, E0(ii)); bounds |DeltaPhi| ... in the tip layer; TeX ctu:tip-kernel (1) Step 3 (Cauchy on D_T^+).
 C4 (C^1 in x: ~150 l): derivative of each piece in x: potentials are Hilbert transforms => derivative = Hilbert transform of E'(T)-type; uses E in C^1 off tip layer.
 Dependencies not in tree: Hilbert transform (PV) calculus; an exact statement tau^{3/2}=cumulN/kTip; second-order Taylor of s^{3/2} with Psi uniform bounds (psiDelta_d2/psiDelta_smooth).
 Recommendation: Cont is the hardest input; the numerics say c*Cont = 0.72..0.95 (all of the O(1/c)), so there is NO slack: the leading 1/c coefficient must be computed exactly (the Hilbert-transform vanishing in C2 is what makes it O(1/c) rather than O(1)).

## RUN 5 BLOCK
STEP 1 DONE (numerics with model chart shift; scripts /home/user/scratch/e7tau/psi_model.py, psi_tab.py, output psi_tab.out):
 Model: tau-hat = tau + Psi(tau)/c, Psi=p0+p1 tau+p2 tau^2; Mc = kTip(c tau^{3/2} + (3/2) tau^{1/2} Psi) (exact Lean form, N=k tau^{3/2});
 sites tau-hat(chi~_k)=theta*lam*|a_k|/kappa+(1-theta)*tau-hat(chi^sh_k) (Mc(chi^sh_k)=k-1/4 solved exactly); Pot,Site,First computed from the Lean definitions
 (only tau(x) enters: log t cancels).  Delta->0 baseline: all three = 0 to 1e-12.
 RESULT (c=200..3200, tx=-2/c..0.5N^{2/3}lam, p=(+-0.3,0.5,0 / 0.4)): c*SUM = 0.72..0.95 (c-independent, smooth across tau=0 and the lobe side),
  c*d/dtau SUM = 0.3..1.1 (bounded).  So Pot+Site+First = O_C1(1/c): the E7 contract is FINE, no Xi move needed.
  Individually: Site, Pot are O(1) (c*Pot = 16.2..256 ~ c*0.08, cancels Site -c*0.0797 to 1/c); First = -0.5/c (value), const.
  Tip: lobe+(4/3)u_+^{3/2} alone = 0.064 c^{-1/2} (0.435 c^{-1/2} at p0=-0.3 near tau=0), deriv ~ 17 c^{1/2}: sizing confirmed; cancelled in C1 by continuum.
 Structure: Pot = int_0^cut 2log|tauHat(x)-lam nu^{2/3}|dnu - int 2 dMc log|tau(x)-tau(y)| + lobe + (4/3)u_+^{3/2}  [G - (4N+1/2)log(kappa/lam) = first integral].
 Site = sum_{k=2}^{2N} log(D_k^2/Dhat_k^2) = -2 sum log(1+slope_Psi(x,chi_k)/c); First = -log(1+slope_Psi(x,chi_1)/c).

STEP 2 (Lean, branch lean-fiveu-e7tau; commits cd84e17c, 707d0356; all axiom-clean, modules build):
 * FiveTerm/UpperE7TauChartRatio.lean: abs_dslope_le, taylor_remainder_le, abs_deriv_dslope_le, le_dslope_of_deriv_ge, dslope_ratio (log dslope f - log dslope (f+h): C1, value<=2eps/m, deriv<=2(M1+M2)eps/m^2).
 * FiveTerm/UpperE7TauChartFirst.lean: tauChartFirst_eq_log_dslope (exact), tauHat_ratio_tip (uniform in base point a), tauChartFirst_reg : TauChartFirst  PROVED.
 * FiveTerm/UpperE7TauChartKernel.lean: chartKer g_x(y)=log dslope tau y x - log dslope tauHat y x; site_first_eq_pieceL; core_sub_airy_eq_pieceL_add_cont
   (pieceTauCore - airyCoreE = pieceL g_x + tauChartCont, off sites, positive slopes); named Props TauChartKernel (PieceReg of pieceL g_x), TauChartCont.
 NUMERICS (kern_check.py): c*pieceL[g_x] = -1.5e-4,-3e-5,-1e-5 (c=200,800,3200) ~ c^-2; ALL of the 0.72/c is in tauChartCont. So Kernel is lower order;
 TauChartCont = PV int E(T)/(tauHat(x)-T) dT, E = Mc o tauHat^{-1} - lam^{-3/2}T_+^{3/2} ~ (3k/8)Psi^2/(c T^{1/2}) (Hilbert transform of T^{-1/2} on T>0 vanishes) + tip layer.
 BLOCKERS for Kernel: pieceL_hasDerivAt needs joint ContDiffOn 2 of the kernel = tauHat C^3 on (0,xi*+2); tree has only HasDerivAt up to 3rd derivative (psiDelta_d3, tauHat_jet), no ContDiff 3 of psiDelta for tau>0.
 For the assembly TauCoreChart <= Kernel+Cont need window-level congr (equality only off Bad7 on the window, x != chiTilde_m for N<m<=2N: needs site monotonicity) not pieceReg_congr.

## RUN 4 BLOCK (rewritten in place)
Commit 1b3680d3: FiveTerm/UpperE7TauChartDecomp.lean (imported after UpperE7TauCoreChart).  PROVED (axiom-clean, module builds):
 `pieceTauCore_sub_airy` (c>0, N_split>=1, all d,x): pieceTauCore - airyCoreE = tauChartPot + tauChartSite + tauChartFirst, pure algebra:
   F_{2N}(u) (finite Airy product), A, B, kappa, lambda, Ks, log 4pi, the (K+1) weights and the pairTail logs all cancel EXACTLY.
 `pieceReg_congr`, and `tauCoreChart_of_parts : TauChartPot -> TauChartSite -> TauChartFirst -> TauCoreChart`.
 Definitions (u=-kappa*sigmaHat(x), N=N_split, cut=2N+1/4):
  tauChartPot  = airyGcl cut u - (4N+1/2) log(kappa/lam) + (pieceThetaK - thetaPot + int_{Ioi Yc} 2Mc' realLogT) + lobeTerm + (4/3) u_+^{3/2}
  tauChartSite = sum_{j<2N-1} (GPair(j+2) - 2 log lam)      [= sum_k log(D_k^2/Dhat_k^2)]
  tauChartFirst= log Tred - langerK x chi1 - log lam         [= log|D_1/Dhat_1|]
 (D_k = tau(x)-tau(chi~_k), Dhat_k = tauHat(x)-tauHat(chi~_k)).
KEY FINDING (numerics /home/user/scratch/e7tau/dec.py, dec2.py): in the delta->0 model (tauHat=tau, Mc=cN, tau(y)=lam*Mc^{2/3}) the Lean-faithful
 Core - E_{2N} vanishes IDENTICALLY (Theta_log = G^tau to 3e-11; Site=0; First=0; constants cancel; lobe cancels (4/3)u_+^{3/2}).  The earlier
 c*(core - E)=0.04 of red_check.py is the python Core using log|D| kernel in the tail, i.e. c*(core_py - E) = -c*(S - I) = -0.0403,-0.0410,-0.0411
 (c=200,400,800) where S - I = midpoint sum minus integral over y>Yc of 2*langerK(x,.) (that term lives in pieceTauTail / TauTailReg, not in Core).
 So TauCoreChart is purely the DELTA>0 CHART SHIFT: all three defects vanish at delta=0 and are O(delta-chart)/c, never O(1) by themselves.
Why 3 inputs and not more (sizes at delta>0 cannot be computed numerically: Psi_delta needs the outer function):
 * First = -log(1 + c^{-1} R(x)), R = dslope(Psi o tau)/dslope(tau) at chi1: O_C1(1/c) from |Psi'|,|Psi''| <= C(1+tau)^{-1/2-j} (E0).  Cheapest; not done:
   no quantitative C^2 estimate of tauHat - tau (Psi o tau) exists in the tree (only sigmaHat_window/strictMono/tred_spec, qualitative).
 * Site = sum_k 2 log|1 + (Psi_x - Psi_k)/(c D_k)|: for k<=N sites are Airy-exact in tauHat (D_k vs Dhat_k differ only by Psi); NOT O(1/c) termwise sum
   (sum is O(1)); it cancels the continuum chart shift inside Pot to O(1/c): Pot+Site is the smooth-kernel midpoint sum of log(D/Dhat)
   against dM_c at nodes M_c(chi~_k)=k-1/4+O(1/k) (site data; tilde_site_defect, PieceFK machinery pieceL_decomp/pieceL2Bound/piece_sites).
   Taper k in (N,2N]: eta_k=(1-theta)*lam*O(k^{-4/3}), flat at k=N to infinite order => sum eta_k/(spacing) = O(1/N) (needs theta flatness).
 * Pot: tip-layer (|tau|<~1/c) has an O(c^{-1/2}) mismatch because Mc(xi*)=0 but (tauHat/lam)^{3/2}(xi*)=O(c^{-1/2}) (Psi(0)!=0):
   lobeTerm + (4/3)u_+^{3/2} alone is c^{-1/2} (derivative c^{1/2}); it cancels against the continuum Theta (closed form tau_potential_closed:
   -Theta+lobe = cL - Re DeltaPhi + 3 pi k m^{1/2} Psi).  Hence lobe+Theta+G must stay ONE input (= TeX ctu:tip-kernel (1) Step 3, Cauchy on D_T^+).
Next: (1) First (needs C^2 bounds on Psi o tau: derive from E0 psiDelta bounds); (2) Site+Pot via smooth-kernel midpoint machinery of PieceFK
 (same shape: pieceL applied to g = log(D/Dhat)); (3) tip layer: Cauchy/analytic estimate of DeltaPhi_delta near xi*.

## RUN 3 BLOCK (rewritten in place)
Done (commits 68a2d465, next): value level of (A) is PROVED.
* Special/AiryGclClosed.lean: airyGcl a u = 2a log(u+S) - 4a/3 + (4/3) u P_u(a) (closed form of G_K by parts: nu s' = (2/3) s),
  hasDerivAt_airyGcl (G' = 2P for all u > -S, C1 across 0), airyGcl_sub_tendsto (anchor), contDiffAt_airyGcl.
* FiveTerm/UpperE7TauCoreAiry.lean: airyFK, airyRp (R = log4pi+(4/3)u_+^{3/2}, C1), airyEK = F-G-R, airyEK_tendsto (anchor at +oo),
  airyEK_hasDerivAt, airyEK_c1_ext (C1 extension across the zeros a_1..a_K, removable lemma exists_c1_ext), abs_sub_le_of_deriv_bound,
  airy_FG_value: |E_K| <= C/K, |E_K'| <= C K^{-5/3} for K>=K0, t >= -(2/3)s(K+1/4), Ai t != 0.  Route: derivative level + anchor at +oo
  (not the shortcut: the anchor at infinity needs only log Ai asymptotic + closed form of G_K, no chart input).
* FiveTerm/UpperE7TauCoreChart.lean: airyCoreE = E_{2N}(u(x)), pieceReg_airyCore (PieceReg, rate 1/c, C1 ext across Bad7 zeros),
  TauCoreChart (named Prop: PieceReg of pieceTauCore - airyCoreE), tauCoreReg_of_chart, pieceReg_tau_of_chart.
OPEN: TauCoreChart (chart bookkeeping, TeX ctu:tip-kernel(1) Step 3).  Numerics: c*(core - E_2N(u)) = 0.04, c*d/dx = -0.07..-0.10 (red_check.py).
Plan for it: Core = [-Theta+lobe closed form (tau_potential_closed) = cL - Re DeltaPhi + 3 pi k m^{1/2} Psi(tau)] + Theta_K + ... ;
sub-lemmas: (i) Theta_K vs G_{2N}(u) via dM_c = d nu (cut M_c(Y_c)=2N+1/4) and kernel langerK = log|tau-tau'| + smooth (midpoint sums as PieceFK),
(ii) sites chi~_k vs a_k (site_data3), (iii) GPair/Tred/lobe vs -R, (iv) C1 across xi*, Bad7.

## RUN 2 BLOCK (rewritten in place)
### Exact Airy statement (numerically pinned; scripts /home/user/scratch/e7tau/{airy_FG,airy_unif,red_check}.py, mpmath 30 digits)
Notation: a_k Airy zeros, m_k=|a_k|, kappa=(3pi/2)^{2/3}, nu_k=k-1/4 (=n(m_k)+O(1/k)), S_K=kappa (K+1/4)^{2/3},
F_K(u)=sum_{k<=K} 2log|u-a_k| - 2log|Ai(u)|,  G_K(u)=int_0^{S_K} 2 log|u+s| (s^{1/2}/pi) ds  (= int_0^{K+1/4} 2log|u+kappa nu^{2/3}| dnu).
  (A)  F_K(u)-G_K(u) = log(4 pi) + (4/3) u_+^{3/2} + E_K(u),  |E_K(u)| <= C/K,  |E_K'(u)| <= C K^{-5/3},
       uniformly for u in [a_{K/2}, U0] (indeed u >= -(2/3) S_K, any U0, in fact all u >= that), off the zeros (F_K is analytic: removable).
  The limit profile is R(u)=log(4pi)+(4/3)u_+^{3/2}: constant for u<0 (NO log|u| term: the (1/4)log terms cancel exactly between
  -2log|Ai| ~ (1/2)log|u|+log pi - 2log|cos| and sum-minus-integral = 2log2+2log|cos| - (1/2)log|u|), and 4/3 u^{3/2} = lobe exponent for u>0.
  Numerics: max_u K|E_K| = 0.161,0.163,0.165 (K=40,80,160); K*|E_K'| = 0.012,0.0079,0.0051 (u range scales with K): E' ~ K^{-5/3}.
  At fixed u: K*E_K(u) -> 1/16 (0.0638).
### Reduction (numerics, red_check.py, e7num model, delta->0, d=0, K=2N)
  c*(pieceTauCore - (F_{2N}-G_{2N}-R)(u(x))) = 0.040,0.038 | 0.041,0.037 | 0.041,0.037 | 0.041,0.037 (c=200..1600, s=1.5 and 0.5 N^{2/3}),
  c*d/dx of the same: -0.07..-0.10 (const), i.e. Core = (F-G-R) + O_C1(1/c); and c*(F-G-R) = -1.03..-0.82 (not small relative). So the other core terms
  (GPair, log Tred - K, -log A, -log B, 3/2(Ks-K), -2(K+1)log kappa, lobeTerm, Sm midpoint sums, chart change) equal -R(u) + O_C1(1/c) EXACTLY in the model:
  R carries the constants log(4 pi), the lobe (4/3)u_+^{3/2} (cancels lobeTerm) and the chart change is trivial (sigma=tau/lambda, M_c=sigma^{3/2} at delta->0,
  u=-kappa sigma, counting n(s)=(2/(3pi))s^{3/2} => dM_c = dnu exactly, cut M_c=K+1/4).  Sum_k 2log|tau(x)-tau(chi_k)| - int 2log|tau(x)-tau(y)|dM_c = [F-G+2log Ai] + weights 2K log(lambda/kappa) (+ smooth kernel midpoint sums, FK-type).
### Proof plan of (A) (no Hadamard, no zeta-regularisation; all needed constants come from Ai'/Ai ~ -sqrt(u) and Mittag-Leffler)
 m_k = kappa nu_k^{2/3}+h_k, |h_k|<=C k^{-4/3} (airyZero_delta_exists).  h_t(s)=1/(t+s), Tail_{K,K'}(phi)=sum_{K<k<=K'} phi(m_k) - int_{K+1/4}^{K'+1/4} phi(s(nu))dnu.
 L1 (convex midpoint): phi convex, nonincreasing on [K+1/4,oo) => -(1/4)|phi'(K+1/4)| <= sum_{K<k<=K'} phi(nu_k) - int_{K+1/4}^{K'+1/4} phi <= 0.   [trap - mid second differences telescope]
 L2: phi_t(nu)=1/(t+kappa nu^{2/3}) is convex decreasing for t+s>0, so |Tail(h_t)| <= C K^{-1/3}(t+S_K)^{-2}.
 ML(real) + Z: E_K'(t) = -2 Tail_K(h_t) for all t>=-(2/3)S_K, t not zero; this uses beta:=lim(B_K-I_K)=0 where B_K=-Ai'(0)/Ai(0)+sum_{k<=K}1/m_k, I_K=2 sqrt(S_K)/pi
   [beta=0: ML at U->oo, riccG(U)=sqrt(U)+O(1/U) (AiryLogDerivAsym), Lambda(U)=sum h_U(m_k)-int_0^oo h_U dnu=O(1/U) by L1 + int_0^{1/4}]
   and Gamma_S(t):=(1/pi) int_0^S s^{-1/2} t/(t+s) ds -> t_+^{1/2} (arctan for t>0; pv log form for t<0: pv int_0^oo = 0).
 Value: E_K(U)->0 as U->oo for fixed K (Ai asymptotic + G_K(U)=2(K+1/4)log U+O(1/U)); E_K(u)=2 int_u^oo Tail_K(h_t)dt = O(K^{-1/3}/(u+S_K)) = O(1/K).
 Estimated ~1200-1500 lines in Special/ (L1,L2 ~250; ML/Z/beta ~300; closed-form G_K, Gamma for both signs of u ~400; assembly ~300).

### Lean status (end of run 2)
Committed on branch lean-fiveu-e7tau (all axiom-clean [propext, Classical.choice, Quot.sound], built with lake build per module; imports added to ModularBootstrap.lean after UpperE7PieceTau):
* Special/AiryTailMidpoint.lean: `tail_midpoint` (convex nonincreasing phi: 0 <= int_a^{a+n} phi - sum phi(a+1/2+j) <= (phi a - phi(a+1/2))/2).
* Special/AiryZeroTailCompare.lean: `airyZero_cell` (|m_k - s(k-1/4)| <= C k^{-4/3}), `airy_tail_h` (|sum_{k=K+1}^{K+n} 1/(t+m_k) - int dnu/(t+s(nu))| <= (kappa/6+6C) K^{-1/3}/(t+s(K+1/4))^2, window t >= -(2/3)s(K+1/4)).
* Special/AiryCellPotential.lean: `airyPcl` (primitive of 1/(t+s(nu)): arctan for t>0, log for t<0), `hasDerivAt_airyPcl`, `airy_integral_inv_cell`, `airyPcl_diff_tendsto` (P_0-P_t -> sqrt t), `airyPcl_pos_bounds`.
* Special/AiryLogDerivTail.lean: `airyBeta_tendsto` (beta_M -> 0: the regularised sum of 1/m_k, from Ai'/Ai ~ -sqrt and Mittag-Leffler), `airy_logderiv_comparison`:
  |sum_{i<K} 1/(t+m_{i+1}) - Ai'(t)/Ai(t) - P_t(K+1/4) - sqrt t| <= (kappa/6+6C) K^{-1/3}/(t+s(K+1/4))^2 for K>=K0, t >= -(2/3)s(K+1/4), Ai(t) != 0.
  This is E_K'(t)/2 for E_K = F_K - G_K - R with G_K' = 2 P_t(K+1/4): derivative level of (A), rate K^{-5/3}.
OPEN (value level of (A)): E_K(u) = O(1/K).  Needs (V1) closed form G_K(u) with d/du = 2 P_u(K+1/4) (u>0: (4/pi)[(W^3/3)log(u+W^2) - (2/9)W^3 + (2/3)uW - (2/3)u^{3/2}arctan(W/sqrt u)];
 u<0, v=sqrt(-u): (4/pi)[(W^3/3)log(W^2-v^2) - (2/9)W^3 + (2/3)uW - (v^3/3)log((W-v)/(W+v))], W=sqrt(kappa)(K+1/4)^{1/3}) and its identification with int_0^{K+1/4} 2log|u+s(nu)|dnu;
 (V2) anchor E_K(U)->0 as U->oo at fixed K (log Ai asymptotic `airyAi_sub_leading_le` + G_K(U)=2(K+1/4)log U+O(1/U)); (V3) integrate E' from u to oo (decay (t+s)^{-2}: int = O(K^{-1/3}/(u+S)) = O(1/K)) across the zeros of Ai
 (E_K is C^1 across them: `airyPart_c1_zero`) and across t=0 (G_K is C^1, closed-form derivative continuous).  ~500-800 lines.  Alternative: value anchor from any single point of the window (derivative bound O(c^{-1}) in x integrates over the O(1) window).

## RUN 1 (previous)

## Numerics (model: /home/user/scratch/e7tau/{tail_split,tau_core}.py, uses e7num/pieces2.py; delta->0, d=0, c=200..1600, s=1.5 and 0.5 N^{2/3})
Lean-aligned pieces (Esm2 = FK + Tau + Tail):
| piece | c*value | c*d/dx | verdict |
| Tau = pieceFTau | -0.12..-0.15 | -0.24..-0.37 | O_C1(1/c) |
| Ttail = -int_{Yc}^inf 2Mc' logT + sum_{k>2N} 2 logT(x,chi_k) (=pieceTauTail) | 0.69..0.97 | 2.4..4.6 | O_C1(1/c), constants converge |
| Core = Tau - Ttail | -0.82..-1.12 | -2.6..-5.0 | O_C1(1/c) |
| log wTail (=-pieceFTail) | -0.12..-0.15 | ~-0.3 | already pieceReg_tail |
Observations: (1) Tau ~= log wTail to 1e-3/c (P_tau := Tau - log wTail = -1.2e-3/c, the old note's number); so Tau is
tiny not by cancellation inside a sub-piece but because Core and Ttail (both ~1/c) cancel to ~1e-3/c (the 1/c terms of the lattice
tail and of the Cauchy remainder are the same, to 3 digits). Not needed for the O(1/c) claim. (2) Every individual
constant (log lambda, log kappa, log pi, 3/2 weights) cancels inside Core only; no smaller sub-piece of Core is O(1/c)
(GPair ~ 2 log lambda each; sum_k log(D^2/D^2hat) is O(1), not O(1/c): the Psi_delta shift s0). So Core is atomic.

## Split implemented
pieceFTau = pieceTauTail + pieceTauCore (UpperE7PieceTau, exact, funext+ring), Core := Tau - Tail (explicit form below).
* Ttail: -int_{Ioi Yc} 2Mc' realLogT + log pairTail_K. Smooth kernel (y>=Yc > x_split), midpoint rule per cell k>2N,
  beta_k <~ lam^2 k^{-2/3} g'', sum to y~O(1) (k<~c): lam^2 c^{1/3} = c^{-1}. Plus pair detuning sum eps'^2 <~ lam^3 c^{1/3}.
  NO Cauchy; same machinery as PieceL2Bound (open for FK) with infinite range; ~900-1200 lines, not done.
* Core: -int_{Ioc xi* Yc} 2Mc' log|tau(x)-tau(y)| + lobeTerm + (log Tred - K(x,chi1)) + consts + (3/2)(Ks-K(x,xi*)) [= const]
  + Airy finite product part + sum GPair. This is E_Gamma of ctu:tip-kernel(1) (Step 3, Cauchy on D_T^+) + shift s0 chart.

## Core: the named input, and can Lean get it from existing results?
Named: `TauCoreReg` (UpperE7PieceTau): PieceReg for pieceTauCore, uniform shape. TeX: ctu:tip-kernel (1), proof Step 3
(constant_term_universality.tex ~l.367ff; used in constant_term_slit_strip.tex proof of cts:shifted-langer, "lobe and continuum" bullet).
Facts found:
 - thetaPot_unified gives Theta in CLOSED form on all x>0 (-cL - lobe + Re DeltaPhi_delta). Proved here:
   `tau_potential_closed`: -Theta + lobeTerm = c L - Re DeltaPhi + 3 pi k m^{1/2} Psi_delta(tau) (no integral). With EeExt_modulus_all
   (||Ee|| e^{Re DeltaPhi} = ||F_delta(zeta_D)||) this is cL - log F_even^exact + log||Ee||, handled C1 by logFexact_c1. So the
   CONTINUUM side of the Cauchy comparison is already an exact analytic identity in Lean; the shifted-Langer s0 is inside DeltaPhi.
 - What remains for Core is Airy-only (c-independent) plus the chart bookkeeping: with sites sigma^_k = |a_k|/kappa (k<=N) exactly,
   the finite product sum_{k<=2N} 2log|u-a_k| - 2 log|Ai(u)| compared with the regularised continuum -2 int log|u+s| d(s^{3/2}) (cut at
   M=2N+1/4) : Hadamard product of Ai + zero asymptotics a_k=-(3pi(4k-1)/8)^{2/3}(1+O(k^{-2})) + Euler-Maclaurin, error O(1/K) in C^1,
   uniformly for u in [a_N.., lobe]. NOT a real-variable consequence of AiryEnergyAsym (energy asymptotics are for Ai'^2+tAi^2, i.e.
   the Clark weights, not for log Ai); needs either complex-sector asymptotics of log Ai (AiryAsymSector/AiryAsymNegComplex exist) or
   Hadamard (AiryCftMittagLeffler) + EM. A purely real route via N_nu fails: int N_nu/(s-t) ~ c^{-2/3}, the Lambda terms are needed
   for O(1/c): this is exactly why TeX uses Cauchy.
 - Estimate: Airy-only lemma (~600-900 lines) + chart bookkeeping linking tauHat/GPair/Tred to it (~600) + C1 extension across xi*, Bad7
   (airyPart_c1_zero/off, gpairExt_c1, logFexact_c1, c1_log_dslope, dslope_c1_at: exist) (~400). Total ~1500-2000 lines. Not started.
 - site_data3 (hdisp, epsU^2<=Cs lam), airyProdTail bounds, tipEnvelope: used for pieceFTail, not for Core (Core only sees a_k, k<=2N).

## Contract notes
* d-range: Core/Tail PieceReg use |d|<=c^{-1/3} (already in PieceReg); d enters only via log Tred - K(x,chi1 d): O(lam|d|)=O(1/c).
* The absolute-radius/nu_s shape (r, nus before P) is kept as in pieceReg_tail.
