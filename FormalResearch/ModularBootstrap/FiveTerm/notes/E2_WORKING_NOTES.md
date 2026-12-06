> Status: done; proof route retained for reference. `E2` is proved (`UpperE2Final.e2`). Declarations are in `THEOREM_MAP.md` (`FiveTerm/Upper*`); the current state is in `../FIVEU_DESIGN.md` (section 4.5) and `../FIVEW_DESIGN.md`. Historical run log: sentences below about work that is planned, open, blocked, remaining or not yet done are those of the run in which they were written.

# FIVE-U E2 plan (worktree reasoner-fiveu-e1, branch lean-fiveu-e2)

## TeX structure (C11 (2) first part, line 961; K3 comb_estimates.tex l.120-137)
L(b) := i*pi + phi_{chi'_1}(b) + sum_{k>=2} [phi_{chi'_k + i e_k} + phi_{chi'_k - i e_k}](b),  phi_z = phiZeta z.
exp L = BD (cexp_phiZeta, as Paper I cexp_logRefComb), L(i/2) = i pi (phiZeta_half_I), holomorphic on band.
Phi~ := L - c Phi0 - DeltaPhi - (i pi - 3/2 phi_{xi*}) splits as
 T1 phi_{chi'_1}-phi_{chi^sh_1}                     (E1: |chi1 - chiSh 1| + sum|chiTilde-chiSh| <= C lam; combPhiDeriv_sub_le)
 T2 detune sum_k [pair - 2 phi_{chi'_k}]              (combPhiDeriv_detune_bound: <= C e'^2 exp(-pi|chi'-|x||); e'_k = eta_k xj1(k) <= (C lam/4) xj1(k))
 T3 2 sum_{k>=2}[phi_{chi'_k} - phi_{chi^sh_k}]       (same E1 sum)
 T4 i pi + phi_{chi^sh_1} + 2 sum_{k>=2} phi_{chi^sh_k} - c Phi0 - DeltaPhi - i pi + 3/2 phi_{xi*}:
    trapezoid EM for F(a)=2 phi_{chi^sh(a)}(b):  sum_{k>=1}F(k) = int_1^inf F + F(1)/2 + R, |R| <= (1/8) int_1^inf |F''|
    (first-order trapezoid with Peano kernel; no F'(1)/12 term needed: only |R|<=C lam)
    int_1^inf F da = 2 int_{chi_1}^inf phi_y M_c'(y) dy  (change of variables a -> y = chi^sh(a), integral_image_eq_integral_abs_deriv_smul)
       = c Phi0 + DeltaPhi - int_{xi*}^{chi_1} (c rhoU + dphi'/pi) phi_y dy   (M_c' = c rhoU/2 + dphi'/(2 pi))
    tip: int_{xi*}^{chi_1}(c rhoU + dphi'/pi) = 2 M_c(chi_1) = 3/2 (FTC), phi_y - phi_{xi*} = O(y-xi*), |dphi'| <= C r^{-1/2} => tip = 3/2 phi_{xi*} + O(lam).
 Bound int|F''|: |F''| <= 2 C e^{-pi|chi-X|}(chi'^2+|chi''|).  Region a<=A0=kTip c/4: chiSh_sizes (a xj1 <= K lam a^{2/3}, |xj2| a <= K xj1) -> C lam.
   Region a>=A0: chi^sh_A0 >= xi*+r0 (r0=1/(4^{2/3}K)), ray_bounds/ray_third: xj1 <= C/(c(1+x)), |xj2|<=C xj1/c; integral_image bound int e^{-pi|chi-X|} chi' da <= 2/pi.
 Detune sum, region a>A0: Riemann sum chi'(k) <= C chi'(a), a in [k-1,k], plus change of variables.
 Re Phi~ = 0 on E_+ : Re phi_y = 0, norm_pair_blaschkeT_eq_one (Paper I re_phi1Comb_eq_zero_of_im_half pattern); Phi~(i/2)=0.
 C^2: Cauchy estimate from sup bound on |Im b - 1/2| <= 3/32 (balls radius 1/32), so only the C^0 bound sup ||Phi~|| <= C lam is proved.
 Phi1 = Phi~ + i pi - 3/2 phi_{xi*}: bounded by C since phi_{xi*} bounded (norm_phiZeta_le).

## Files (all new FiveTerm/UpperE2*.lean)
 UpperE2Comb    generic comb log L: exp, holomorphy, L(i/2), Re on E_+
 UpperE2EM      trapezoid Euler-Maclaurin, complex F
 UpperE2Cov     chiSh monotone/unbounded, image identity, int g(chi) chi' <= int g, Riemann sum
 UpperE2Tip     tip identity
 UpperE2Fpp     int |F''| <= C lam
 UpperE2Det     detune / site sums <= C lam
 UpperE2Bound   zeroth-order bound ||Phi~|| <= C lam
 UpperE2Final   Cauchy, shell, theorem e2 : E2
Size estimate 2.5k lines.

## Final status
e2 : E2 PROVED (UpperE2Final.lean; e2_of_e1 (h : E1) : E2, e2 := e2_of_e1 e1). Axioms: propext, Classical.choice, Quot.sound.
Files: UpperE2{Comb,EM,Cov,Fpp,Pot,Tip,Sites,EMsite,Det,Bound,Final}.lean (~2450 lines), branch lean-fiveu-e2, not pushed.
Statement notes: E2's range R is E1's with ν0max := min(E1.ν0max, kTip/10) (so 2*Nsplit <= kTip c/4 - 1); allowed since R is existential.
Edge C^2 bounds from sup bound on |Im b-1/2|<=3/32 by two Cauchy steps (radius 1/64), constant 4096*(A1+A2*Ce+pi+3/2*Cs)+1.
No false clause found in E2.
