# FIVE-U E3 plan (worktree reasoner-fiveu-e4ibp, branch lean-fiveu-e3, files FiveTerm/UpperE3*.lean)

## What E3 says (UpperEstimates.lean) and TeX
cts:SDV-upper (C11 (2) l.917-923, proof l.963): for x >= x_split, hhat0(c'x^2/3) e^{c'L} = hankelAmp (cos Theta_x + e),
 Theta = 2 pi M_c + pi/2 + Dphi + theta, |theta| <= C c'^{-2/3}, |e| <= C((c'N)^{-1}+c'^{-1}); band integral integrable and
 |int_{t(x_split)}^inf hhat0 V| <= C c'^{-4/3} F_c.

## Inputs already in the tree
* Hankel rep (UpperCfuHankel.upperCfu_hankel_of_e1_e2, valid for all x>0):
  -hhat e^{cL} = sqrt(2c/3x) e^{i pi/4} int conj(A_x(v+i/2)) e^{i c phiDual(v,x)} dv,
  A_x(b) = EeExt b * exp(DeltaPhi - 3/2 phiY xi* + F) * b^{1/2} (1+eps_H(k b)),  F = Phi~ (E2), k = 4 pi c x/3.
  So hhat e^{cL} = -sqrt(2c/3x) e^{-i pi/4} J, J = int_{E+} A e^{c phi_x}, phi_x = Phi0 + i(4pi/3)x(b-i/2) (Paper I phiX, EdgePhaseData for edgePhi0Blaschke).
* Paper I Upper/Saddle: lemma_SD_V_prime (needs A analytic zero-free on the whole strip edgeStrip delta': FALSE here: A has the
  inverse sqrt branch point b_br = i(1/2+eta_delta) of EeUpper = (1-(1-delta)zeta_D)^{-1/2} EsmExt, eta ~ delta ~ K log c'/c').
  Strip of half-width <= eta/2 is useless (Gaussian width c'^{-1/2} >> eta). The five-piece contour of SD_V needs the upper chord at
  height u0 >> eta, which crosses the cut Re b = 0, Im b >= 1/2+eta.
* OuterS3: Ee = (1-(1-delta)zeta_D)^{-1/2} Esm on bandUpper(1/16), Esm zero-free, C^-1 (1+|Re b|)^{-1/2}e^{-2pi|Re b|} <= |Esm| <= C(..),
  |(log Esm)'|+|(log Esm)''| <= C; |Ee(v_x+i/2)| = |F_delta(e^{-i psi})|.  E2: Phi~ C^2 bounds Cλ on |Im b -1/2| <= 1/16, Re Phi~=0 on E+.
* zeta_D^2 = (sqrt2 - cosh pi b)/(cosh pi b + sqrt2) (UpperEdgeIdentity.neg_Tcx_xiStar_eq), so 1-(1-delta)zeta in (-inf,0] iff
  zeta real >= 1/(1-delta) iff cosh pi b in (-sqrt2,0) real iff Re b = 0 (0<Im b<1): cut is exactly {Re b=0, Im b >= 1/2+eta}.

## Route chosen (dip contour, no Hankel loop)
Only the right half-edge is deformed (edge reflection: e^{-i pi/4} J = 2 Re (e^{-i pi/4} int_0^inf)).  Path from i/2:
 up at Re=0 to height u_d (< eta/2, below branch point), right at u_d to v1 = v_x/2, up at v1 to u0, right at u0 to v_x-u0,
 diagonal b_x + r e^{-i pi/4}, |r| <= l (l = sqrt2 u0) down to height -u0, right at -u0 to infinity (+closing vertical, as Paper I).
 All Cauchy steps use rectangles on which A is analytic (dip rectangle: strip |Im b-1/2|<eta; others: Re b>0).
 Bounds: Re phi_x(v+i(1/2+u)) = (4pi/3)u(F(v)-x)+R, |R|<=C3|u|^3/6 (Paper I SD.7); on pieces at height u>=u_d decay e^{-c n u_d s_x (v_x-v)};
 |A(b)| <= K |A(b_x)| e^{M|b-b_x|}, K ~ eta^{-1/2} (|g| <= explicit via cosh formula).  Needs n u_d >= C log n: delta = K_delta log c'/c' with
 K_delta >= Kmin(nu_0) (ParamRange is existential, we choose it).
Local diagonal: Paper I localPosIntegral_asymp only uses hA.holo/nonzero/logDeriv(2) on the diagonal segment: copy with hypothesis on a convex set S.

## Steps / modules (new files UpperE3*.lean)
 S1 UpperE3Slit   : slit geometry of g = (1-(1-delta)zeta_D)^{-1/2}; analytic off the cut; explicit lower bound on |1-(1-delta)zeta|.
 S2 UpperE3Local  : local Gaussian lemma on a convex set S (copy of SDVprime.localPosIntegral_asymp).
 S3 UpperE3Deform : Cauchy deformation of int_0^inf to the dip path.
 S4 UpperE3Bounds : dip/middle/outer piece bounds; S5 UpperE3SD: abstract slit two-saddle theorem.
 S6 amplitude inputs (log-derivative bounds of Ahat, eps_H), S7 modulus/phase identification (Theta mod 2pi, hankelAmp), S8 assemble E3(1).
 S9 E3(2,3): Cardy V asymptotics, integrability, IBP in cos Theta_x using theta' = O(lambda).
Size: E3(1) ~4-6k lines, E3(3) ~2k (design said 2-3k total; underestimate as for E4).

## Status at handback
Committed: UpperE3Local (local Gaussian lemma), Contour (dipped contour identity), Pieces (chord/vertical/outer bounds),
Axis (Re of axis piece = 0), Descent (`slit_two_saddle`: abstract slit two-saddle descent, edgeIntegral = 2P(cos Θ + err)).
Remaining for E3(1): instantiate slit_two_saddle for A_x (analyticity off the cut, growth K~η^{-1/2}, log-derivative bounds on a
disc, edge reflection, integrability/closing decay, K_δ ≥ Kmin), x_split−ξ_* lower bound, modulus identity, phase identification.
Then E3(2),(3): Cardy V asymptotics, integrability, IBP with θ'=O(λ).

## Status (end of session)
Committed on lean-fiveu-e3 (not pushed): GrowthHyp restriction; slit geometry + LocalAmp calculus; smooth amplitude / slit factor as LocalAmp;
edge phase, decay, tails, reflection; growth/analyticity/decay of Aamp; e3_descent (slit_two_saddle instantiated for Aamp delta F k, guard in place).
NOT done: (i) comb/Hankel export with Hermiticity from E1+E2 (CombData for the F of upperCfu_hankel_of_e1_e2; UpperCfuComb helpers are private);
(ii) modulus identity |Ee(b_x)| = |F_delta(e^{-i psi})| and phase identification Theta = 2 pi Mc + pi/2 + DphiPh + theta, |theta| <= C c^{-2/3};
(iii) shell assembly: numeric hypotheses of e3_descent for x >= xsplit, delta = K log c / c, Kmin(nu0) via xsplit_ge;
(iv) clause 2 IntegrableOn; (v) clause 3 band integral (needs theta' = O(lambda), i.e. an x-derivative phase analysis not supplied by clause 1).
