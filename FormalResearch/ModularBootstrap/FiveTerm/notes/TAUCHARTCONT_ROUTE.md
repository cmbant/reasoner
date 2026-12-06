> Status: done; proof route retained for reference. `TauChartCont` is proved by this route (`UpperE7TauChartCont*`, `UpperE7TauChartContProof.tauChartCont_regOf`).
>
> Historical working notes (run logs of the FIVE-U/FIVE-W lanes). Declarations named here as Virasoro statements may have been retired since; `../FIVEW_DESIGN.md` records what is current.

# TauChartCont via a finite rectangular logarithmic contour

This is the finite-cut form of the comparison in `ctu:tip-kernel` (1),
used in `cts:shifted-langer` (1) for the reference vacuum. The rectangle
replaces the principal-value calculation and separate tip-layer estimate.

## Chart and phase

Write $w=\tau(y)$, $h=\Psi_\delta/c$, $f(w)=w+h(w)$, and $K=ck_{\rm tip}$.
The E0 holomorphic extension gives a fixed disc on which
$|h|+|h'|=O(c^{-1})$. Integrating the derivative on segments gives
$|f(w)-f(v)|\ge |w-v|/2$ throughout the disc and
$\Im f(w)\ge \Im w/2$ in its upper half. The real trace is strictly
increasing. These facts are formalized in `UpperE7TauChartHol` and used on
the rectangle in `UpperE7TauChartContProof`.

Use the square roots continuous from the upper half-plane and put
$p=\sqrt w$, $q=\sqrt{f(w)}$. The phase from the paper is
$$
 P(w)=K(2p^3+3hp-2q^3).
$$
The Taylor remainder has negative sign. In Lean the exact algebraic
identities in `UpperE7TauChartPhase` give the quadratic cancellation directly.
$$
 P=-K h^2\frac{p+2q}{(p+q)^2},\qquad
 P'=\frac{3K}{2}\left(\frac{h^2}{p(p+q)^2}-\frac{2hh'}{p+q}\right).
$$
Both roots have nonnegative real and imaginary parts on the closed
upper half-plane, so $|p+q|\ge |p|$. On the three upper sides, the old
coordinate is separated from zero, so $|P|+|P'|=O(c^{-1})$.
The leading counting discrepancy on the positive real axis away from
the tip is $-3k_{\rm tip}\Psi_\delta(w)^2/(8c\sqrt{w})$.

## Real trace and orientation

Set $r=\tau(Y_c)$, $b=f(r)$, $a=-R/4$ and $H=R/4$ for a disc of radius
$R$. The rectangle has bottom $a\to r$, with the other three sides
$\Gamma$ oriented $r\to a$. The matched model cut is
$A=\lambda(2N+1/4)^{2/3}$. The two cuts have count $2N+1/4$.
For $t=f(u)$, $u=\tau(x)$, the real trace satisfies
$$
 \Re P(w)=2M_{\rm ex}(w)-2M_{\rm mod}(f(w)),\qquad
 \pi\Im P(u)=\Lambda_{\rm ex}(u)-\Lambda_{\rm mod}(t).
$$
The upper branch gives $p=i\sqrt{-w}$ on $w<0$, so the cubic contributes
$-i(-w)^{3/2}$. This is the sign of Lean's `lobeTerm`.

Apply Cauchy's theorem to $P'(w)\Log(f(w)-t)$ on the rectangle whose
lower edge is at height $\varepsilon>0$. On that edge
$|P'|\le C_c(1+|\Re w|^{-1/2})$, by the unfactored derivative.
The lower Lipschitz estimate controls the logarithm by a constant times
$1+|\Re w-u|^{-1/4}$, so the product is bounded by a constant times
$1+|\Re w|^{-3/4}+|\Re w-u|^{-3/4}$. Dominated convergence applies even
when $u=0$. On the real edge,
$\Log(f(w)-t+i0)=\log|f(w)-t|+i\pi\mathbf{1}_{w<u}$
away from the pole. The fundamental theorem of calculus for the continuous
imaginary phase, split at its finitely many derivative exceptions, gives
$$
 -\int_a^r \Re P'(w)\log|f(w)-t|\,dw + \pi\Im P(u)
   =\Re\int_\Gamma P'(w)\Log(f(w)-t)\,dw + \pi\Im P(a).
$$
This sign and orientation are proved in `chartPhaseLog_contour`.

## Finite-cut bridge and regularity

Splitting `thetaPot` at `pieceYc` cancels the far integral.
`pieceThetaK` and the integral of `chartKer` change the remaining logarithm
to $\log|\hat\tau(x)-\hat\tau(y)|$. `AiryGclIntegral` identifies the model
closed form with its log integral away from its coincident upper
endpoint. Subtracting $2(2N+1/4)\log(\kappa/\lambda)$ removes the scale
factor. `tauChartCont_eq_langer_potentials` puts both potentials in their
unscaled Langer coordinates. `tauChartCont_eq_arc_add_cut` combines them
with the lobe and gives
$$
 \tauChartCont =
    \Re\int_\Gamma P'(w)\Log(f(w)-t)\,dw
    +\pi\Im P(a)
    +2\int_b^A \log|s-t|\,dM_{\rm mod}(s)
    -\frac32g_x(\xi_*)
    -\frac{|a_1|\lambda}{\kappa}\partial_y g_x(\xi_*),
 \qquad g_x(y)=\operatorname{chartKer}(x,y).
$$
The cut integral is oriented. Its signed total doubled mass is
$2(M_{\rm mod}(A)-M_{\rm mod}(b))=\Re P(r)$. The model density is
nonnegative, so the bounds of the log and reciprocal kernels on the
cut interval multiply $|\Re P(r)|$ directly. A fixed positive real
separation for each splitting parameter and sufficiently large charge
keeps $t$ strictly below both $b$ and $A$. At the coincident endpoint, the
literal Lean closed form `airyGcl a (-airyCell a)` would need the
additional term `4 * a * Real.log (2 * airyW a)` for $a>0$ to recover the
integral's continuous value.

Differentiating the separated arc and cut in $t$ gives the $C^1$
bound in `chartContourRepresentative_reg`. The composition with
$\hat\tau(x)$ has bounded derivative on the physical window, and the two
subtractions have the $O(c^{-1})$ bounds from the mixed chart-kernel
estimates. The radius and splitting upper bound are chosen before the
cutoff parameters. The right-side gap, charge threshold, and bound
constant may then depend on the fixed parameters, as in `PieceReg`.

The mpmath checks for the phase, orientation, cut, and bottom estimates
are in `/home/user/scratch/codex/tauchart_scratch/`.
