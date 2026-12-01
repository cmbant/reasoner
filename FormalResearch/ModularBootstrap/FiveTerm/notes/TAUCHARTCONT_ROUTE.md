# TauChartCont: rectangular logarithmic contour route

This replaces steps C2-C4 of the Run 6 plan in `E7_TAU_NOTES.md` (PV identity for T^{-1/2}, separate tip layer, C1 in x).
Status: paper-level route, not yet in Lean.

Lead checks (done):
* Taylor identity: with g(w) = 2ck w^{3/2}, h = Ψ/c, the term 3kΨ w^{1/2} = g'(w) h, so P = -[g(w+h) - g(w) - g'(w)h]
  = -h^2 ∫_0^1 (1-v) g''(w+vh) dv = -(3/2) ck h^2 ∫_0^1 (1-v)(w+vh)^{-1/2} dv. Hence |P| + |P'| = O(1/c) on the upper sides.
* On the real axis Re P / 2 = M_ex(f(w)) - M_mod(f(w)) (definitions below), consistent with `UpperE7TauTail`/`thetaPot_unified`.
* f(w) - t ≠ 0 in the open upper rectangle since Im f ≥ Im w / 2 (needs sup|h'| < 1/2 on the disc: `psiDelta_smooth` bounds, c large).
To check while formalising: the boxed identity's sign conventions against `lobeTerm`, and the Lean bridge (last paragraph of the route)
that the unfolded `tauChartCont` equals D(t) plus the two smooth subtractions (both O(1/c) by `k3_chartKer_bounds_full`).

## Route (external suggestion, checked by the lead)

**Replace** C2–C4 of `ModularBootstrap/FiveTerm/notes/E7_TAU_NOTES.md` by the following route to `TauChartCont`. It improves even on the earlier proposed regularized Cauchy kernel: no inverse chart in the complex plane, PV calculus, Poisson-kernel limit, or separate tip-layer analysis. It also avoids an extra positive-tail integral by putting the right side of the rectangle at the actual finite cut.

Write $w=\tau(y)$, $k=k_{\rm tip}$, $f(w)=w+\Psi_\delta(w)/c$, $h=\Psi_\delta/c$ and, with upper-half-plane branches,

$$P(w)=2ckw^{3/2}+3k\Psi_\delta(w)w^{1/2}-2ckf(w)^{3/2}.$$

Use the E0 holomorphic extension on a small fixed disc. Real symmetry and $\sup|h'|<1/2$ imply $\Im f(w)\ge\Im w/2$ above the diameter and $|f(w)-f(z)|\ge |w-z|/2$ on the disc (integrate $h'$ on the segment). Thus $f$ is increasing on the real interval. On its image put $U(s)+iV(s)=P(f^{-1}(s)+i0)$, using only a **real** inverse for notation. The boundary identities are

$$U=2(M_{\rm ex}-M_{\rm mod}),\qquad \pi V=\Lambda_{\rm ex}-\Lambda_{\rm mod},$$

where $M_{\rm ex}(f(w))=ckw_+^{3/2}+(3k/2)\Psi(w)w_+^{1/2}$, $M_{\rm mod}(s)=ck(s_+)^{3/2}$. In particular, these are absolutely continuous, not necessarily increasing. On $w<0$ the imaginary parts of $w^{1/2},w^{3/2}$ are $\sqrt{-w},-(-w)^{3/2}$ respectively; the lobe signs are as in `lobeTerm`. For positive $w$ bounded away from zero, the leading counting discrepancy is **negative**, $-3k\Psi(w)^2/(8c\sqrt w)$.

**Exact cut bridge.** Set $r=\tau(Y_c)>0$, $b=f(r)$, $A=\lambda(2N+1/4)^{2/3}$ and $t=f(\tau(x))$. Both counts at $b,A$ equal $2N+1/4$. Choose a rectangle with bottom from $-R$ to $r$, top at height $H>0$, all in the local disc. Choose $R,H$ fixed sufficiently small, then restrict the E7 window/splitting radius so the evaluation points stay strictly between the vertical sides, separated from the upper three sides $\Gamma$ (oriented $r\to-R$); the right separation follows from `pieceYc` and `xsplit` at fixed positive $\nu_0$. Constants and eventual charge thresholds may depend on $P$; this is permitted by `PieceReg`. Put $a=f(-R)<0$. The quantity needed is

$$D(t)=-2\int_a^b\log|s-t|\,dM_{\rm ex}(s)+2\int_a^A\log|s-t|\,dM_{\rm mod}(s)+\pi V(t).$$

The following identity is the proposed central lemma:

$$\boxed{D(t)=\Re\int_\Gamma P'(w)\Log(f(w)-t)\,dw+\pi V(a)+2\int_b^A\log(s-t)\,dM_{\rm mod}(s).}$$

The last integral is oriented and nonsingular, since both cuts are right of $t$. Proof: apply Cauchy's theorem to $P'(w)\Log(f(w)-t)$ on a rectangle shifted upward by $i\epsilon$ and let $\epsilon\downarrow0$. On the bottom, $\Log(s-t+i0)=\log|s-t|+i\pi\mathbf1_{s<t}$. Its real integral is $\int_a^b U'\log|s-t|-\pi(V(t)-V(a))$. Adding the arc, rearranging and changing the model cut from $b$ to $A$ gives the identity. For Lean, the bottom integral can be written entirely in $w$, using $\Re P'(w)$ and $\Im P'(w)$; substitution in the model integral is ordinary real monotone change of variables. No PV or complex inverse. For the limit, $|P'(u+i\epsilon)|\le C_c(1+|u|^{-1/2})$ on the bottom (differentiate the three terms; only $\Psi w^{1/2}$ has an inverse-square-root derivative). Bi-Lipschitzness bounds the log by $C+|\log|u-u_t||$, $f(u_t)=t$. The product is integrable, also if $u_t=0$ (or use Hölder $3/2,3$). This supplies dominated convergence and the boundary FTC for $V$.

**Uniform estimate.** On the three upper sides, $|w|$ and $|f(w)-t|$ are bounded below for fixed $P$. The exact Taylor formula

$$P(w)=-\tfrac32 ck\,h(w)^2\int_0^1(1-v)(w+vh(w))^{-1/2}\,dv$$

implies $|P|+|P'|=O(c^{-1})$ there, by ordinary differentiation (uniform bounds for $\Psi,\Psi'$). This also gives $|V(a)|=O(c^{-1})$. At the cut $U(b)=O(c^{-1})$, so $|A-b|=O(c^{-2})$ from the model derivative $\asymp_P c$. The cut correction is $O(c^{-1})$, as is its $t$ derivative. Differentiate only the nonsingular right-hand expression: $\partial_t\Log(f(w)-t)=-1/(f(w)-t)$. Composition with $\widehat\tau(x)$ gives $O_{C^1}(c^{-1})$ on the whole window, including both tips. No need to differentiate the real logarithmic potential at a singularity.

**Lean-specific bridge, before doing contour calculus.** Unfold `tauChartPot` (`UpperE7TauChartDecomp`) and `tauChartCont` (`UpperE7TauChartKernel`). Split `thetaPot` at `pieceYc`; `pieceThetaK` cancels the smooth part of `realLogT`. Adding $\int2M_c'g_x$ changes the remaining kernel to $\log|\widehat\tau(x)-\widehat\tau(y)|$. The `airyGcl` normalization subtracts $2(2N+1/4)\log(\kappa/\lambda)$, giving exactly the model integral in $D$; use $\lambda^{-3/2}=ck$, $(4/3)\kappa^{3/2}=2\pi$. The remaining subtractions are $-3g_x(\xi_*)/2-|a_1|\lambda\partial_y g_x(\xi_*)/\kappa$. Thus the target is $D$ plus these smooth terms. Prove equality off any junk set and use `pieceReg_congr_window` to supply the smooth representative. Use `langerTau_eq_of_gt` / `LangerTauInv` for the exact $N=k\tau^{3/2}$ relation, and the definition of `psiDelta` for the other half of the counting identity. `tau_potential_closed` is an alternative exact elimination, not needed in addition to this split.

**Missing small lemma:** `Special/AiryGclClosed.lean` proves the closed form's *u*-derivative and anchor, but does not identify it with the log integral. The shortest proof of that identity is to differentiate `airyGcl a u` in **a**, extending `hasDerivAt_airyPcl` from $u+s(a)>0$ to $u+s(a)\ne0$ (negative-log case via `Real.log_abs`). The derivative is $2\log|u+s(a)|$ off its single singularity. At $u=-v^2<0$, write $W=\sqrt\kappa a^{1/3}$; the log terms combine to

$$\frac4{3\pi}\{(W^3-v^3)\log|W-v|+(W^3+v^3)\log(W+v)\}.$$

This has a removable continuous value at $W=v$; split the FTC there, use integrability of the log and the zero anchor at $a=0$. No PV of $1/(u+s)$ is needed. (The literal Lean closed form at the singular point may have a junk value: use the extension in the FTC.) This is the outstanding integral bridge, not a new Airy asymptotic.

**Smooth kernel:** keep the proved `core_sub_airy_eq_pieceL_add_cont`. With $S=\operatorname{dslope}\tau$, $J=\operatorname{dslope}(\Psi\circ\tau)$, use $g=-c^{-1}\int_0^1 J/(S+vJ/c)\,dv$. Uniform fourth derivatives of the charts and the weighted Hadamard formula give $\|g\|_{C^3}=O(c^{-1})$. For `pieceL` itself only $O(1)$ bounds on the mixed derivatives are necessary; reserve the $O(c^{-1})$ bound for the two subtractions above. Reuse `contDiffOn_dslope_joint`, `psiDelta_smooth`, `pieceL_bound`, `pieceL_hasDerivAt`; cut off in both coordinates to meet the latter's global domain. The derivative bound needs joint $C^3$ of the kernel (chart $C^4$).

