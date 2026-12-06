> Status: done; proof route retained for reference. `E5` is proved (`UpperE6Tail.e5_of_e6`, via the real-axis tail `E5Tail`, which is the upper half of `E6`; `UpperE5Final.e5` takes it as hypothesis). Declarations are in `THEOREM_MAP.md` (`FiveTerm/Upper*`); the current state is in `../FIVEU_DESIGN.md` (section 4.5) and `../FIVEW_DESIGN.md`. Historical run log: sentences below about work that is planned, open, blocked, remaining or not yet done are those of the run in which they were written.

# E5 notes (branch lean-fiveu-e5, worktree reasoner-fiveu-e4ibp)
E5 = UniformEst: exists C(c,d,P): |u|+|hhat| <= C e^{-cL-2 pi x} (x>=0); h, hhat continuous on [0,oo); DecayBound c C for both;
StripContinuation c h H0.  h = envProfile c h0Vir, hhat = hankelTransform srcVir.w h.
## Sources
* strip continuation: H0 = h0Vir = EeExt * BD. EeExt holo on |Im|<1/2+etaDelta (OuterS3Ext), BD holo on |Im|<7/8, |BD|<=1 (UpperCfuProduct.bd_strip, needs |epsPrime|<=1/8 from E1).
  real: EeExt_real_pos (im=0), pairProd_real (E6Real), blaschkeT real; even: EeExt_neg, bd_neg.
* hhat for x>=xsplit: e3_clause1 (E1,E2): hhat e^{cL} = hankelAmp*(cos+e), |e|<=C/c, hankelAmp<=Cd e^{-2 pi x}.
* u for x>=xsplit: NEEDS real-axis tail |BD(x)|*|Ee(x)| <= C e^{-cL-2 pi x}. This is the upper half of E6 (two-sided asymptotics,
  combAmp<=C e^{-2pi x}); not in tree (E9Real only gives x<=xi*-rs). Named hypothesis E5Tail (discharged by `e5tail_of_e6`).
* compact [0,xsplit]: continuity (u: BD,Ee continuous; hhat: continuousOn_hankelTransform after DecayBound of h via radialLift_integrable_of_decay).
## A3: c11_membership from E5: pmix_crossing_b with FloorData of ofProblem (Integrality/Atom.lean pattern), a=c/12>=max totalShift 1.
## Log
- [done, committed] UpperE5Shell (imp'), UpperA3 (a3_membership: E5 -> UniformEst membership; c11_membership_of_shell)
- [done, committed] UpperE5Strip (h0Vir_stripContinuation, envProfile_continuousOn, bd_real), UpperE5Decay (e5_clauses: decay+continuity from tails on [X,oo))
- [done, committed] UpperE5Final: e5 (E1->E2->E5Tail->E5), membership_of_tail. `E5Tail` (real-axis tail of h0 for x>=xsplit; upper half of E6) is discharged by `e5tail_of_e6`. build of UpperE5Final OK.
