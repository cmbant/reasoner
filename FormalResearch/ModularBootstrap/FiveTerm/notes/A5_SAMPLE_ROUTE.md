# A5 step (2): flat bound on the E8(iii) model sample

Lead checks (done): with z = (n/c)^{2/3}, R(1-e^{-A_n}) <= R A_n <~ z * z log c and |qSub| <~ z^2 give coshm1_n <~ z^2 log c
(and <~ z); with Ai'(a_n)^4 ≍ n^{2/3} and |a_n| ≍ n^{2/3} the model sample p_n <~ c^{-4/3} log c (flat) and <~ λ n^{-2/3}.
The n^{1/3}-loss bound suggested in run 4 is not enough: Σ p_n λ n^{2/3}/(n-n0) would be c^{-1} log c. Sent to A5 run 5.

## Route (external suggestion, checked by the lead)

`ModularBootstrap/FiveTerm/notes/A5_WORKING_NOTES.md`, step (2), flags a real obstacle if one uses only the coarse bound $\Pi_n\lesssim\lambda n^{-2/3}$. But E8(iii) multiplies its relative error by the **model** sample, not by $\Pi_n$. Bound the model directly, using existing E1 middle-height lemmas.

For $n_0<n\le N$, abbreviate $z=c^{-2/3}n^{2/3}$, $A_n=2^{2/3}\tau_{\rm reg}(a(\chi_n))|a_n|$, $R=R_\delta(\chi_n)$. `UpperE1MidQsub.mid_facts` gives $0<A_n\lesssim z\log c$, $|q_{\rm sub}|\lesssim z R e^{-A_n}$, $\tau_{\rm reg}\lesssim c^{-2/3}\log c$. From the small-tip chart and `detuneR`, $R\lesssim z$; `upsilon_bounds` bounds $\Upsilon$. Therefore

$$R(1-e^{-A_n})\lesssim z\min(1,z\log c),\quad |q_{\rm sub}|\lesssim z^2,$$

and the explicit `coshm1_mid_eq` (including its buffers) gives $0\le\mathrm{coshm1}_n\lesssim z^2\log c$ and $\mathrm{coshm1}_n\lesssim z$. Constants may depend on $P$. The four additive $S_2$ terms are bounded by $z^2\log c$ individually, using $n\ge1,n\le N\lesssim c$; the relative $S_1$ buffer is bounded. Thus, for the actual E8 model,

$$p_n=\frac{\mathrm{coshm1}_n}{2\pi^2(|a_n|-|a_1|)\Ai'(a_n)^4}\ \lesssim\ \min(c^{-4/3}\log c,\lambda n^{-2/3}).$$

Use the existing inverse Airy derivative bounds in `UpperE8C5VPrime` ($\Ai'(a_n)^4\asymp n^{2/3}$), and gap lower bounds. This stronger **flat** bound is enough; no need for the proposed $n^{1/3}$ loss, which would in fact be insufficient for the $\lambda n^{2/3}/(n-n_0)$ sum by itself. In E8(iii), the right-cell indicator is zero throughout the window sum. Now

- $\sum p_n(n^{-2}+\lambda n^{-1/3}+\lambda n^{2/3}/(n-n_0))\lesssim c^{-4/3}\log c$ (split the last sum at $2n_0$, use $\lambda N^{2/3}=O(1)$).
- $\sum p_n\lesssim c^{-1/3}$ by the second bound; hence both $c^{-1}\log c$ terms, including the near-$N$ denominator, cost the target error.
- $n\le n_0$ costs $O(c^{-1/3}\delta)$ directly by E8. Replacing $\Ai'(a_n)^{-4}$ by $\pi^2/|a_n|$ uses the flat bound against its summable relative error.

Also remove the explicit $C_I$ buffers from the model **before** midpoint quadrature: $n^{-4/3}R(1-e^{-A_n})\lesssim c^{-4/3}\log c$ times $S_1$ has bounded total $S_1$ except the $c^{-1}\log c$ slot, which uses the coarse mass bound. The four weighted $S_2$ terms sum respectively as $c^{-4/3}\log c\sum n^{-2}$, $c^{-4/3}\sum n^{-1}$, $c^{-5/3}\sum n^{-2/3}$, $c^{-2}\sum n^{-1/3}$: all acceptable. This is why the small additive $c^{-4/3}n^{1/3}$ buffer produces a logarithm.

**Direct agent target:** export a `UniformEstBuf` bound for the model sum and these weighted errors, using `mid_facts`, `upsilon_bounds`, `coshm1_mid_eq`, not a new hypothesis on E8. For the smooth midpoint step use the two unbuffered summands separately, with their scaled $C^2$ bounds (`UpperE8C5{Amp,QSig,Height}`, ETauReg, ECsubReg). The flat size suggests $|F''(a)|\lesssim c^{-4/3}\log c/a^2$; prove it by the existing relative jet bounds and the pointwise size of the positive comparison $R(1-e^{-A})$, rather than using only a charge-independent `WOn` bound. This continuous-index estimate still has to be supplied. Fixed end cells cost the flat bound. Keep the identical `CsubUp` in both sides of `window_hat_decomp`; use E4's $O(\delta+c^{-1})$ `B0ev` comparison, not an $O(\lambda)$ replacement. The final slit primitive match uses `UpperA5Slit.c14_slit_band_mean` and `weighted_window_finite_part`; `tip_match` is only a vanishing-cutoff identity. In TeX name the two primitives once: $-1/y-y+4y/(1+y^2)$ and $-1/(3y^3)+1/y-y+y^3/3$, both zero at 1.

