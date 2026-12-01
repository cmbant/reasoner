# E7 piece F_tau (branch lean-fiveu-e7tau) -- notes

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
