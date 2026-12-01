# E7 piece F_tau (branch lean-fiveu-e7tau) -- notes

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
