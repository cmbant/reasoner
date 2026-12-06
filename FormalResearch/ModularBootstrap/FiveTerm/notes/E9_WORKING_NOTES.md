> Status: done; proof route retained for reference. `E9` is proved (`UpperE9Final.e9`; general weight `gw_e9_uncond`). Declarations are in `THEOREM_MAP.md` (`FiveTerm/Upper*`); the current state is in `../FIVEU_DESIGN.md` (section 4.5) and `../FIVEW_DESIGN.md`. Historical run log: sentences below about work that is planned, open, blocked, remaining or not yet done are those of the run in which they were written.

# E9 notes (branch lean-fiveu-e9, worktree /home/user/scratch/wt/reasoner-fiveu-e1)

Statement E9 (UpperEstimates.lean): integrability and  int_{(0,t_-]} (|u| + |uhat|) |V| dt <= C e^{-c/C}, t_- = c/3 (xi*-rs)^2.

## Plan (TeX: Lemma C14 first bullet; Lemma G for h0, SD_H lowered edge for hhat)
Exponent bookkeeping, x in (0, x_-], x_- = xi* - rs, L(x) = 2 pi x/3:
* V:   |V(t)| <= 4 e^{c L(x)}                       (kernelK_le_exp_slit, coefficients 1,-2,1)  [UpperE9V]
* hhat (Im b = eta = 1/2 - h):  hhat = (2 pi c/3) int h0(b) H0(k b) b dv  (edge_hankel_representation + integral_edge_eq_line)
  |h0(b)| <= |Ee||BD|, |BD(b)| = exp Re L, L = c Phi0 + DeltaPhi + Phi1 (e2), Re Phi0(v+i eta) <= -(4pi/3) h (xi* - rs/4)
  by MVT in Im b with d/dy Re Phi0 = (4pi/3) Re pMap >= (4pi/3)(1/pi) arsinh(sin pi y) (sinh(pi p)=-i sinh(pi b)).
  |H0(kb)| <= sqrt(2/pi) |kb|^{-1/2} e^{-k eta}.  Net exponent per c:  (4pi/3) h (x - xi* + h') <= -(2pi/3) h rs.   [UpperE9Edge]
* h0 on real axis: |BD(x)| <= exp(c U(x) + O(1)), U(x)=rieszU(x)=majorantReal x <= -L(x) - 2.228 rs^{3/2}
  (monotone sum<=integral for log|T_y(x)| increasing in y, quantile change of variables, pair detune, site shift (E1))  [UpperE9Real]
* integrability: bounded & measurable (uhat continuous, V continuous) on a finite interval.
* assembly: exp bounds -> C e^{-c/C} with C ~ 1/kappa.
## Log at bottom (all items done).
- [done, committed] UpperE9V (|V|<=2e^{cL}), UpperE9Phi (Re Phi0 <= -(4pi/3)h(xi*-h) at Im b = 1/2-h), UpperE9Edge (SD_H lowered edge + bound),
  UpperE9Hat (hhat_facts; hhat_mul_V_le: |hhat| V <= A e^{C2} c^{1/2} delta^{-1/2} x^{-1/2} e^{-kappa c}, kappa=(2pi/3) h rs).
- [done] UpperE9Real*: real-axis |BD(x)| <= exp(cU(x)+err): Fr x y = log tanh(pi(y-x)/2)+log tanh(pi(y+x)/2); pair bound via
  |tanh(u+iv)|^2=(cosh2u-cos2v)/(cosh2u+cos2v); monotone sum<=integral over quantiles chiSh; change of variables (real G);
  2M' = c rho_U + dphi'/pi; rieszU(x)=majorantReal x <= -slitL x - 2.228(xi*-x)^{3/2}.
- [done, committed] UpperE9Real: norm_BD_real_le (||BD(x)|| <= exp(c*majorantReal x + A + B*Ce), 0<x<=xi*-rs, under E1 data and Ce*lam<=rs/2),
  via quantile shift chiSh_le_chiQuantile (|dphi|<=C0), monotone sum<=integral (sum_realLogT_quantile_le), riesz_real_identities, pair_real_core.
  (Switched to simpler route: no dphi' change of variables needed.)
- [done] UpperE9Final: h0 bound on real axis (EeExt bound * norm_BD_real_le * Vker_bounds * majorantReal_g_deficit/slitDeficit_ge), assembly of e9.
- [DONE] UpperE9Pt (u_mul_V_le), UpperE9Final (e9 : E9, axioms: propext, Classical.choice, Quot.sound). lake build UpperE9Final succeeds.
  Assembly: e9 from e1, e2 (range meet, r0 = min r1 r2 xi*/2), integrand <= a1 + a2 t^{-1/4}, integral <= a1 T + (4/3) a2 T^{3/4} <= C e^{-c/C}, C = max 1 (2/kappa').
