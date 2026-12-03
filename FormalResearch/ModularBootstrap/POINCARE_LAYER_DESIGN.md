# Shared Poincaré Identification Layer Design (SPIN-Z Part B & INT-5A)

Design for the common `PSL(2,ℤ)` Poincaré-series identification and crossing layer shared by **SPIN-Z** (`spinning_integer_{poincare,liouville,multipliers}.tex`: `isl:F0`, `isl:F1`, `isl:I2`(2), `spinnotes:L0b`(2)–(3), `L2`(3), `eq:L2`–`eq:L4`) and **INT-6** (`integrality_lattice.tex`: Lemma INT-5A `int:poinc` (1)–(2), `INT6_LEAN_PATH.md` package 2).

## 1. Minimal Common Interface & Unified Theorem

Both lanes consume the **same single atomic object**: the **elementary common-shift Poincaré series** indexed by $(A, B) \in \mathbb{C}^2$ with integer spin $m := A - B \in \mathbb{Z}$ and real common shift $s \in \mathbb{R}_{\ge 0}$:
- **Seed:** $\psi_{A,B,s}(\tau) := \sqrt{y}\,e^{2\pi i m x} e^{-2\pi (A+B) y}(1 - e^{-4\pi s y})$ for $\tau = x + iy \in \mathbb{H}$.
- **Poincaré sum:** $P_{A,B,s}(\tau) := \frac{1}{2}\sum_{v \in \mathrm{gammaSet}\,1\,1\,0} \psi_{A,B,s}(\gamma_v \cdot \tau)$ (no coset quotient; see §2).
- **Spectral density** ($c \in \mathbb{N}^+$, $E > |J|$, $t_{L,R} = (E \pm J)/2$):
  $$\rho^{(c)}_{A,B,s}(E, J) := \frac{2\,S(m, J; c)}{c\sqrt{E^2 - J^2}}\bigl(C_c(A, t_L)C_c(B, t_R) - C_c(A+s, t_L)C_c(B+s, t_R)\bigr), \quad \rho_{A,B,s} := \sum_{c \ge 1} \rho^{(c)}_{A,B,s}.$$

**One generic theorem serves both lanes.** For any $A, B \in \mathbb{C}$ with $A - B = m \in \mathbb{Z}$ and $s \ge 0$:
1. *(Modularity)* $P_{A,B,s}$ converges absolutely and locally uniformly on $\mathbb{H}$ and is $\mathrm{SL}(2,\mathbb{Z})$-invariant.
2. *(Fourier–Laplace expansion)* For all $\tau = x + iy \in \mathbb{H}$,
   $$P_{A,B,s}(\tau) = \psi_{A,B,s}(\tau) + \sqrt{y}\sum_{J \in \mathbb{Z}} e^{2\pi i J x}\int_{|J|}^\infty e^{-2\pi y E}\rho_{A,B,s}(E, J)\,dE$$
   with absolute convergence of the $c$-sum, $E$-integral, and $J$-sum.
3. *(Joint-Laplace $S$-crossing)* For all $\beta_L, \beta_R \in \mathbb{C}$ with $\operatorname{Re}\beta_i > 0$ (in particular all real $\beta_L, \beta_R > 0$), the joint Laplace integral converges absolutely and satisfies
   $$\sum_{J \in \mathbb{Z}}\int_{|J|}^\infty X_{\beta_L,\beta_R}(t_L, t_R)\,\rho_{A,B,s}(E, J)\,dE = -\bigl(X_{\beta_L,\beta_R}(A, B) - X_{\beta_L,\beta_R}(A+s, B+s)\bigr),$$
   where $X_{\beta_L,\beta_R}(z_L, z_R) := e^{-2\pi(\beta_L z_L + \beta_R z_R)} - \beta_L^{-1/2}\beta_R^{-1/2} e^{-2\pi(z_L/\beta_L + z_R/\beta_R)}$ (matching `spinThermalX` on $\mathbb{R}_{>0}^2$).

Allowing complex $(A, B)$ costs zero extra work over real $(A, B)$: negative real $A = -a/2$ (needed for $f_{\rm vac}^{(a)}$) already uses complex square roots in `chiC`, and `SpinZChiralKernel.norm_chiC_sub_le` and `SpinZChiralLaplace.integral_chiC_sq_gaussian` already accept arbitrary $A \in \mathbb{C}$.

### What each lane consumes from this theorem

| Consumer | Instantiation of $(A, B, s)$ | Minimal additional bridge |
|---|---|---|
| **INT-5A (`int:poinc` (1)–(2))** | $A_0 = \frac{B_0+J_0}{2}$, $B_0' = \frac{B_0-J_0}{2}$, $s(E') = \frac{E'-B_0}{2} \ge 0$ for $E' \in [B_0, B]$ | Integrate (1)–(3) against $-d\eta(E')$ (`η = ηp - ηm`, equal mass) by Fubini using existing `abs_poincOpSigned_le` (`Integrality/Kernel/BasicBound.lean`). Zero mass cancels $B_0$, yielding `poincOpSigned J0 ηp ηm`, an atomless slice measure $\mathcal{K}\eta$, and $\int X_{\beta_L,\beta_R}\,d(\eta + \mathcal{K}\eta) = 0$. Never pushes a measure through unfolding or Fourier inversion. |
| **SPIN-Z `eq:L3` & 2.1d (`eq:L2`)** | 4-term sum $(\epsilon_L,\epsilon_R) \in \{0,1\}^2$, sign $(-1)^{\epsilon_L+\epsilon_R}$, $(2ab^2+j+N\epsilon_L, 2ab^2+N\epsilon_R, M)$ | **Key simplification (2.1d blockers (ii)–(iii) dissolved):** `SpinS22Strip.spinG_eq_cosine_integral` *already* proves $\Phi(2\sqrt{a}x_L, 2\sqrt{a}x_R) = -\iint \Phi \cos\cos$ for all $\Phi \in \mathrm{SpinTestClass}\,a$ directly from `fourier_odd` — no cosine FT or Fourier inversion needed. On $b \in \mathbb{R}$, `h8F` equals the 8-point shift `eq:L2` in ~30 lines; `SpinDTensorCayley` (`spin_tensor_cayley_hasSum`, `spin_double_coeff_zero`) extracts `eq:L3` on $\mathcal{L}_{\rm odd}$ at real $b$ (no complex Cayley needed); 1D identity theorem in $b$ extends `eq:L3` to $|\operatorname{Im}b| \le \frac12$; `spinZ_L0a_dense` + `spinZ_L0b_part1` + `spinZ_H8_strip` + `spinZ_L11_L12_narain` extend `eq:L3` to $\overline{\mathcal A}_{\rm spin}$ ($a \ge 100$, $6 \mid N$). |
| **SPIN-Z `L.2`(3) & 2.1e (`L.0b`(3))** | 4-term sum $(-a/2+\epsilon_L, -a/2+\epsilon_R, a/2)$ for $P[f_{\rm vac}^{(a)} - f_{\rm vac}^{(0)}]$ | $c=1$ density matches `rhoV` (`nuV`), $c \ge 2$ matches `rhoSigTail a 0`, identity seed gives $-\delta_{(0,0)}+\delta_{(1,0)}+\delta_{(0,1)}-\delta_{(1,1)}$, proving crossing for $\mu_{\rm Poinc}$. **Narain shortcut:** for $B$, skip $\mathbb{H}$ and analytic continuation completely — prove $\int X_{\beta_L,\beta_R}\,dB = 0$ directly for real $\beta_L, \beta_R > 0$ by two 1D real shifted-Gaussian Poisson summations (`Real.tsum_eq_tsum_fourier` + `fourierIntegral_gaussian`) and $R$-integration. Then `SpinDTensorCayley` gives $\int \Phi\,d\mu_{\rm ref} = -\Phi_{\rm vac}$ on $\mathcal{L}_{\rm odd}$; `eq:L17` (from `L.3`(1)–(2)) extends it to $\overline{\mathcal A}_{\rm spin}$ and gives `eq:L13`. |

## 2. Work Packages in Dependency Order

Existing verified pieces reused directly: `FormalResearch.NumberTheory.kloo` (`norm_kloo_le`, `kloo_one`), `SpinZChiralKernel` (`chiC`, `norm_chiC_sub_le`), `SpinZChiralLaplace` (`integral_chiC_sq_gaussian`), `SpinZH8Kernel`/`SpinZH8Holo` (`chiC_differentiable_A`, `h8F`, `spinZ_H8_strip`, `h8F_continuousOn_strip`), `SpinS22Strip.spinG_eq_cosine_integral`, `SpinDTensorCayley`, `SpinZL0aCayley.spinZ_L0a_dense`, `SpinZBeffBound.spinZ_L0b_part1`, `SpinZDominanceNarain.spinZ_L11_L12_narain`, `Integrality/Kernel/{Defs,BasicBound}`.

Verified Mathlib APIs (probed in this worktree): `EisensteinSeries.gammaSet`, `gammaSetEquiv`, `summable_norm_eisSummand`, `UpperHalfPlane.im_smul_eq_div_normSq`, `Real.tsum_eq_tsum_fourier`, `Continuous.fourier_fourierInv_eq`, `Real.fourier_real_eq_integral_exp_smul`, `Real.fourierInv_eq_fourier_neg`, `fourierIntegral_gaussian`, `ZMod.stdAddChar_coe`.

### Dependency DAG

```
P1 (BottomRows) ──┐
                  ├──► P4 (Unfolding) ──► P5 (CrossingContinuation) ──┬──► P6a (INT-5A)
P2 (ChiralLaplace)┴──► P3 (CommonShiftInversion) ──┘                  ├──► P6b (SPIN-Z 2.1d + eq:L3)
                                                                      └──► P6c (SPIN-Z mu_ref / 2.1e)
```

| Pkg | Module (under `FormalResearch/ModularBootstrap/`) | Est. lines | Difficulty | Scope |
|---|---|---|---|---|
| **P1** | `Poincare/BottomRows.lean` | ~180 | Mechanical (Haiku-able) | Bezout lift `gammaOfRow` on `gammaSet 1 1 0`; `poincareSum ψ τ := (1/2) * ∑' v, liftSeed ψ v τ`; $\mathrm{SL}(2,\mathbb{Z})$-invariance via `gammaSetEquiv`; absolute convergence from `summable_norm_eisSummand` ($k=3$) under `‖ψ τ'‖ ≤ C(y₀) (τ'.im)^(3/2)`; split into $c=0$ (identity) + $\sum_{c \ge 1} \sum_{d_0 \in (\mathbb{Z}/c\mathbb{Z})^\times} \sum_{n \in \mathbb{Z}} \psi(\gamma_{c,d_0}(\tau+n))$ with $\gamma_{c,d_0}(\tau+n) = \bar d_0/c - 1/(c^2(\tau + d_0/c + n))$. |
| **P2** | `Poincare/ChiralLaplace.lean` | ~180 | Mechanical (Haiku-able) | Generalize `integral_chiC_sq_gaussian` to $c > 0$ and $t \in (0,\infty)$ (`∫ t in Ioi 0, √(2/t) C_c(A,t) e^{-2πpt} = p^{-1/2} e^{-2πA/(c^2 p)}`, $\operatorname{Re}p > 0$, $A \in \mathbb{C}$); bounds on `chiC c A t` and `chiC c A t - chiC c (A+s) t` for arbitrary $A \in \mathbb{C}$, $s \ge 0$; $L^1$ bound for $k_{c,y,A}$ and continuous/bounded/$L^1$ bounds for $k_{c,y,A} - k_{c,y,A+s}$. |
| **P3** | `Poincare/CommonShiftInversion.lean` | ~260 | **New analysis (hardest core step)** | Common-shift convolution $h_{c,y,A,B,s}(v) = ((k_A - k_{A+s}) * \check k_B + k_{A+s} * (k_B - k_{B+s})^\vee)(v)$: continuity on $\mathbb{R}$ (`continuous_of_dominated`), $L^1$ (Tonelli), $\mathcal{F}^{-1} h(u) = p^{-1/2}\bar p^{-1/2}(e^{-2\pi A/(c^2 p)-2\pi B/(c^2\bar p)} - e^{-2\pi(A+s)/(c^2 p)-2\pi(B+s)/(c^2\bar p)}) = O((y^2+u^2)^{-3/2}) \in L^1$, pointwise inversion via `Continuous.fourier_fourierInv_eq`, and change of variables $E = 2t + J$ giving $h(J) = \int_{|J|}^\infty \frac{2}{\sqrt{E^2-J^2}}\Delta_{c,A,B,s}(E,J) e^{-2\pi y E}\,dE$. |
| **P4** | `Poincare/Unfolding.lean` | ~220 | Mechanical / light analysis | Apply `Real.tsum_eq_tsum_fourier` to each $(c, d_0)$ block of $\psi_{A,B,s}$ (no `IsAddFundamentalDomain`, no Fourier uniqueness needed!); shift $u = x + d_0/c$ to get $e^{2\pi i(m\bar d_0 + J d_0)/c}$, sum over $d_0$ to form `kloo c m J`, then sum over $c \in \mathbb{N}^+$ via Fubini (`tsum_comm` + `integral_tsum`) to prove `elementary_poincare_expansion`. |
| **P5** | `Poincare/CrossingContinuation.lean` | ~260 | **New analysis** | Joint-Laplace convergence on $\{\operatorname{Re}\beta_L > 0\} \times \{\operatorname{Re}\beta_R > 0\}$; write $K(z,w) = H(z-iw, z+iw)$ on $\operatorname{Re}z > |\operatorname{Im}w|$ where $(z-iw)t_L + (z+iw)t_R = zE - iwJ$ and $(\beta_L\beta_R)^{-1/2} := \beta_L^{-1/2}\beta_R^{-1/2}$ (product of principal branches, holomorphic on $\operatorname{Re}\beta_i > 0$). Prove 1D holomorphy in $z$ and $w$ via `hasDerivAt_integral_of_dominated_loc_of_deriv_le` + `differentiableOn_tsum_of_summable_norm`, apply two 1D identity theorems from $\beta_{L,R} = y \mp ix$ ($S$-invariance of $P_{A,B,s}$) to get `elementary_poincare_crossing` on $\mathbb{R}_{>0}^2$. |
| **P6a** | `Integrality/Kernel/PoincareIdent.lean` | ~220 | Mechanical (Haiku-able) | INT-5A (1)–(2): Fubini integration of P1, P4, P5 against $-d\eta(E')$ using `BasicBound`; identifies spectral density with `poincOpSigned J0 ηp ηm`, constructs atomless slice measure $\mathcal{K}\eta$, proves $\int X_{\beta_L,\beta_R}\,d(\eta + \mathcal{K}\eta) = 0$. Completes INT-6 package 2. |
| **P6b** | `Spin/SpinZH8ShiftAndPairing.lean` | ~260 | Moderate analysis | (i) 2.1d (`eq:L2`): `h8F_eq_shift_real` on $b \in \mathbb{R}$ from `spinG_eq_cosine_integral` (and on `SpinCertifiedT` across $|\operatorname{Im}b| \le \frac12$); (ii) 4-term P5 + `SpinDTensorCayley` at real $b$ + 1D analytic continuation in $b$ gives `eq:L3` on $\mathcal{L}_{\rm odd}$ across $|\operatorname{Im}b| \le \frac12$; (iii) $M_2$-density (`spinZ_L0a_dense`) + `spinZ_L0b_part1` + `spinZ_L11_L12_narain` extends `eq:L3` to `SpinTestClass a` ($a \ge 100$, $6 \mid N$). |
| **P6c** | `Spin/SpinZRefCrossing.lean` | ~250 | Moderate analysis | (i) 4-term P5 at $(-a/2+\epsilon_L, -a/2+\epsilon_R, a/2)$ matches `rhoV`/`rhoSigTail a 0`, giving crossing for $\mu_{\rm Poinc}$; (ii) direct real-Gaussian Narain crossing $\int X_{\beta_L,\beta_R}\,dB = 0$ via double 1D shifted-Gaussian Poisson summation + $R$-integration; (iii) `SpinDTensorCayley` gives $\int \Phi\,d\mu_{\rm ref} = -\Phi_{\rm vac}$ on $\mathcal{L}_{\rm odd}$ (`L.2`(3)), and conditional on `eq:L17` (`L.3`(1)–(2)) extends it to `SpinTestClass a` + `eq:L13` (completing 2.1e). |

### Analysis of the hardest step (P3) & why this route beats alternatives

The hardest step is **P3 (unfolding + Fourier inversion with $O(E)$ threshold cancellation at $J=0$)**, paired with **P5 (two-variable continuation)**.
- **Why convolution + `Continuous.fourier_fourierInv_eq` beats pairing against test functions:** Mathlib already provides `Continuous.fourier_fourierInv_eq` (`Inversion.lean:193`), requiring only `Continuous h`, `Integrable h`, and `Integrable (𝓕 h)`. Forming the common-shift difference *before* convolving makes $k_A - k_{A+s}$ continuous, bounded, and $L^1$ on all of $\mathbb{R}$, so continuity of $h$ at every $J \in \mathbb{R}$ (including $J = 0$) is a 5-line `continuous_of_dominated` proof — avoiding the spin-edge / origin / tail case split in `integrality_lattice.tex` line 84. Moreover, $1/p + 1/\bar p = 2y/(y^2+u^2)$ gives $\mathcal{F}^{-1} h(u) = O((y^2+u^2)^{-3/2}) \in L^1(\mathbb{R})$. Avoiding pointwise inversion via test functions would still need the same Fubini + chiral Laplace transform plus a density/continuity step to recover pointwise equality, giving no net savings.
- **Why `Real.tsum_eq_tsum_fourier` beats `IsAddFundamentalDomain` + Fourier uniqueness:** Applying `Real.tsum_eq_tsum_fourier` (`PoissonSummation.lean:98`) directly to each $(c, d_0)$ block $x \mapsto \psi_{A,B,s}(\gamma_{c,d_0}(x+iy))$ unfolds the $n$-sum and reconstructs the $J$-series in one call, bypassing fundamental domains and uniqueness of Fourier coefficients.
- **Why `1/2 * ∑' v : gammaSet 1 1 0` beats a coset quotient:** `gammaSetEquiv 0 g` is already a Mathlib equivalence, making $\mathrm{SL}(2,\mathbb{Z})$-invariance a 3-line `Equiv.tsum_eq` and absolute convergence a 1-line application of `summable_norm_eisSummand`.

## 3. Audit of the Papers' Arguments (Gaps & Imprecisions Found)

No mathematical errors or sign bugs were found (all Kloosterman phases $e^{2\pi i(m\bar d_0 + J d_0)/c}$, Jacobians $2\,dE/\sqrt{E^2-J^2}$, and crossing signs match across both papers and existing Lean definitions `kloo`, `rhoC`, `poincOpSigned`). Minor gaps / omitted justifications to account for in Lean:

1. **`spinning_integer_poincare.tex`, `isl:F1` (line 30) vs `isl:I2`(2) (line 217) — integer vs real shift:** `isl:F1` states $M \in \mathbb{Z}_{\ge 1}$, but `isl:I2`(2) applies `isl:F1`(1) with real shift $s = a/2 - m > 0$. The proof works for any real $s \ge 0$; our generic theorem states $s \in \mathbb{R}_{\ge 0}$.
2. **`spinning_integer_poincare.tex`, `isl:F1`(1) proof (line 94) — transform sign & series reconstruction:** (i) The product of chiral transforms at $p = y - iu$, $\bar p = y + iu$ is $\mathcal{F}^{-1} h(u) = \int h(v) e^{+2\pi i u v}\,dv$ (not $\mathcal{F} h(u)$); the paper's "Fourier transform" is a minor notation slip, harmless because $\mathcal{F}(\mathcal{F}^{-1} h)(J) = h(J)$. (ii) Reconstructing $P(\tau)$ from termwise $c$-block Fourier coefficients omits stating continuity/1-periodicity of the $c \ge 1$ sum and Fourier-series convergence (`Real.tsum_eq_tsum_fourier` handles this cleanly).
3. **`spinning_integer_poincare.tex`, `isl:F1`(3) proof (line 98) — branch of $(\beta_L\beta_R)^{-1/2}$:** The proof uses $(\beta_L\beta_R)^{-1/2}$ on $\{\operatorname{Re}\beta_i > 0\}$ without noting which branch is holomorphic there (since $\arg\beta_i \in (-\pi/2,\pi/2)$, $\beta_L\beta_R \notin (-\infty,0]$, so the principal branch equals $\beta_L^{-1/2}\beta_R^{-1/2}$ and is holomorphic).
4. **`integrality_lattice.tex`, Lemma INT-5A proof (lines 84–86) — continuity & Fubini omissions:** (i) Line 84's continuity proof of the Fourier density omits the large-$E$ tail ($E > R$) and leaves the moving lower endpoint $|J|$ in the compact-interval dominated convergence implicit; using the convolution form from P3 avoids all edge/origin/tail splitting. (ii) Line 86 implicitly swaps $\int d\eta(E')$ with $\int dv \int dE$ before applying Fourier inversion; our P6a avoids this by inverting for a single $(A_0, B_0', s(E'))$ first and integrating against $d\eta$ last.
5. **`integrality_lattice.tex`, Lemma INT-5A proof (line 92) — complex $\beta_i$ in continuation:** Lines 63 and 92 state absolute convergence of the joint Laplace transform only for real $\beta_L, \beta_R > 0$, then invoke `isl:F1`(3)'s holomorphic continuation which needs $\operatorname{Re}\beta_L, \operatorname{Re}\beta_R > 0$ (immediate from the same $\min(\operatorname{Re}\beta_L, \operatorname{Re}\beta_R)$ bound).
6. **`spinning_integer_liouville.tex`, `spinnotes:L2`(3) proof (line 175) — Narain modularity omitted:** Line 175 quotes $\Theta_R(i\beta) = \beta^{-1}\Theta_R(i/\beta)$ without proof and never proves full $\tau$-modularity $\Theta_R(-1/\tau) = |\tau|\Theta_R(\tau)$ (or two-variable $(\beta_L, \beta_R)$ crossing) needed to apply `isl:F1`(3) to $F_{\rm ref}$; also invokes `isl:F1`(3) for non-integer shift $s = a/2$ plus the Narain integral. P6c closes this cleanly via direct double 1D real Poisson summation on $(\beta_L, \beta_R) \in \mathbb{R}_{>0}^2$.

## 3a. Corrections and revised order (independent review, Codex gpt-6.2-sol, 2026-12-03)

Corrections to section 2:
- **P1:** `Im(γτ) ≤ 1/Im τ` holds only for `c ≠ 0`; split off the identity rows `(0, ±1)` before comparing norms. `summable_norm_eisSummand` is pointwise summability over all integer rows: restrict to primitive rows and prove local uniformity separately (Eisenstein compact majorant, `EisensteinSeries/UniformConvergence`). The determinant-one API is `ModularGroup.im_smul_eq_div_normSq` (the `UpperHalfPlane` version takes a `GL` matrix with `|det|`). Split P1 into (P1a) row lift, invariance and compact convergence and (P1b) row indexing and residue phases (`mem_gammaSet_one`, `IsCoprime.exists_SL2_row`, `ZMod.isUnit_intCast_iff_isCoprime`; keep the actual top-left entry of the lift until reduction mod `c`; cover `c = 1` explicitly).
- **P2 is mostly wrappers:** `integral_Ioi_chiC_laplace` already proves the half-line transform for complex `A, p` at `c = 1`; use `A/c^2` and `theta_eq` for the prefactor; reuse `integrableOn_chiC_laplace` and the zero-extended difference estimates in `SpinZBromwichChiral` (whose `c` is the real part of the Laplace parameter).
- **P3:** sound. Use `BddAbove.continuous_convolution_{left,right}_of_integrable`, `Integrable.integrable_convolution`, `Real.fourier_mul_convolution_eq`; `Continuous.fourier_fourierInv_eq` needs integrability of the *forward* transform: transfer the inverse-transform bound by `Real.fourierInv_eq_fourier_neg`. The common shift gives `O(|u|^{-3})`.
- **P4:** use `Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable` (no hand-made compact-uniform summability of translates).
- **One shared row estimate for P4, P5, P6a:** absorb `e^{C sqrt E}` into part of the thermal decay, substitute `u = sqrt(E^2 - J^2)` (`E dE / sqrt(E^2-J^2) = du`); the row integral is `≤ (2/λ) e^{-λ|J|/2}` for weight `e^{-λE}`, covering `J = 0`, both spin signs and the `J`-sum; keep the `c^{-2}` factor for the absolute interchange.
- **P5:** sound with local majorants: holomorphy of the direct Laplace term once, on balls where both real parts are bounded below (`Complex.differentiableOn_tsum_of_summable_norm` needs a uniform bound on the open set); for real temperatures continue in `w` at fixed `z > 0` and evaluate at `w = i(β_L - β_R)/2`; a second continuation in `z` gives the full complex domain.
- **P6a:** `poincOpSigned` is the density against `dω_J = dE/sqrt(E^2-J^2)`, the shared theorem gives a `dE` density: the bridge divides by `sqrt(E^2-J^2)` on `E > |J|`. The Fubini majorant is not `abs_poincOpSigned_le` (already integrated and summed) but `abs_poincKernel_sub_one_le` applied to `K_c(E') - K_c(B_0)`, uniform `O(BE/c^2)` on the source interval. Reuse `klooReal_coe`, `continuousOn_poincOpSigned`.
- **P6b:** needs holomorphy of the spectral side too: `chiC_differentiable_A` termwise, local domination for integral and sum, closed-strip dominated convergence. For `M_2` limits transfer the slice bound via `narainBJ_apply` and `B ≤ 2 B_eff`; `spinZ_L11_L12_narain` gives a dominated row density; the trace theorem takes `spinEvalT Φ` (keep radial and spectral coordinates explicit).
- **P6c:** the full-class pairing and `eq:L13` need `eq:L17` (from `L.3`, after `eq:L3`): an early thermal/Laguerre milestone and a later full-class milestone. For Cayley use `spin_tensor_cayley_integral` on the positive and negative pieces and subtract (`spin_tensor_cayley_iff` is for one positive measure with the Virasoro vacuum source).
- **Narain shortcut:** works, with a mixed Gaussian. With `L(m,w) = (m/R + wR/2, m/R - wR/2)` and `Q = L^T diag(β_L, β_R) L`: `det Q = β_L β_R`, `Q^{-1} = S Q(β_L^{-1}, β_R^{-1}) S` (`S` swaps lattice indices). Complete the square in the first Poisson sum, keep its modulation phase in the second (`fourier_gaussian_pi'`); for the radius integral compare with the diagonal theta at `min(β_L, β_R)` and use `thG_le`, `lintegral_narainB`, `lintegral_W_gSing_lt_top`. This proves real joint crossing; full `τ`-modularity of `F_ref` additionally needs continuation back to the physical slice.

**Revised order.** (0) `h8F_eq_shift_real` (2.1d, the literal `eq:L2` shift form is `spinning_integer_poincare.tex` line ~38): expand the eight terms of `h8F`, rewrite `chiC` with real square roots, apply `spinG_eq_cosine_integral` (`SpinS22Strip.lean`), bounded cosines and `hΦ.int` for linearity, stated with `spinEvalT`; with the existing strip theorems this closes 2.1d. No Poincare dependency. (1) P2 + single-`c` P3 (checks at `J = 0` and a negative `J`). (2) P1a, P1b. (3) P4, P5 with the shared row estimate. Narain crossing independently. (4) P6a (completes INT-6 package 2), P6b, P6c early milestone; P6c full class after `eq:L17`.

## 4. Specification for Package P1 (split into P1a/P1b per section 3a; fix the identity rows)

Create `FormalResearch/ModularBootstrap/Poincare/BottomRows.lean` (target ~180 lines, axioms `[propext, Classical.choice, Quot.sound]`):

```lean
namespace FormalResearch.ModularBootstrap.Poincare

/-- Explicit `SL(2, ℤ)` matrix with bottom row `v = ![c, d]` (from Bezout `Int.gcd_eq_gcd_ab`). -/
def gammaOfRow (v : EisensteinSeries.gammaSet 1 1 0) : SL(2, ℤ)

/-- Bottom row of `gammaOfRow v` is `v`. -/
lemma gammaOfRow_bottom (v : EisensteinSeries.gammaSet 1 1 0) :
    ![(gammaOfRow v : Matrix (Fin 2) (Fin 2) ℤ) 1 0,
      (gammaOfRow v : Matrix (Fin 2) (Fin 2) ℤ) 1 1] = v.1

/-- Action of `v ∈ gammaSet 1 1 0` on `ψ : ℍ → ℂ` via `gammaOfRow v`. -/
noncomputable def liftSeed (ψ : ℍ → ℂ) (v : EisensteinSeries.gammaSet 1 1 0) (τ : ℍ) : ℂ :=
  ψ (gammaOfRow v • τ)

/-- `T`-periodic invariance: any `γ ∈ SL(2, ℤ)` with bottom row `v` gives `ψ (γ • τ) = liftSeed ψ v τ`. -/
lemma liftSeed_eq_of_bottom {ψ : ℍ → ℂ} (hT : ∀ τ : ℍ, ψ (ModularGroup.T • τ) = ψ τ)
    (γ : SL(2, ℤ)) (v : EisensteinSeries.gammaSet 1 1 0)
    (hv : ![(γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1] = v.1)
    (τ : ℍ) : ψ (γ • τ) = liftSeed ψ v τ

/-- Evenness: `liftSeed ψ (-v) τ = liftSeed ψ v τ` (`-γ` acts identically on `ℍ`). -/
lemma liftSeed_neg {ψ : ℍ → ℂ} (hT : ∀ τ : ℍ, ψ (ModularGroup.T • τ) = ψ τ)
    (v : EisensteinSeries.gammaSet 1 1 0) (τ : ℍ) :
    liftSeed ψ ⟨-v.1, ...⟩ τ = liftSeed ψ v τ

/-- Poincaré series `P[ψ](τ) = (1/2) ∑_{v ∈ gammaSet 1 1 0} ψ(γ_v • τ)`. -/
noncomputable def poincareSum (ψ : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (1 / 2 : ℂ) * ∑' v : EisensteinSeries.gammaSet 1 1 0, liftSeed ψ v τ

/-- Absolute convergence under the weight-3 bound `‖ψ τ'‖ ≤ C (τ'.im)^(3/2)` on `τ'.im ≤ 1 / τ.im`. -/
theorem summable_norm_liftSeed {ψ : ℍ → ℂ} (hT : ∀ τ : ℍ, ψ (ModularGroup.T • τ) = ψ τ)
    {τ : ℍ} {C : ℝ} (hC : ∀ τ' : ℍ, τ'.im ≤ τ.im⁻¹ → ‖ψ τ'‖ ≤ C * τ'.im ^ (3 / 2 : ℝ)) :
    Summable fun v : EisensteinSeries.gammaSet 1 1 0 => ‖liftSeed ψ v τ‖

/-- **`SL(2, ℤ)`-invariance** of `poincareSum ψ` under absolute convergence (via `gammaSetEquiv`). -/
theorem poincareSum_smul {ψ : ℍ → ℂ} (hT : ∀ τ : ℍ, ψ (ModularGroup.T • τ) = ψ τ)
    (hsum : ∀ τ : ℍ, Summable fun v : EisensteinSeries.gammaSet 1 1 0 => liftSeed ψ v τ)
    (g : SL(2, ℤ)) (τ : ℍ) : poincareSum ψ (g • τ) = poincareSum ψ τ

/-- Decomposition into identity coset (`c = 0`) and `(c : ℕ+, d₀ : (ZMod c)ˣ, n : ℤ)` blocks. -/
theorem poincareSum_eq_seed_add_tsum {ψ : ℍ → ℂ} (hT : ∀ τ : ℍ, ψ (ModularGroup.T • τ) = ψ τ)
    {τ : ℍ} (hsum : Summable fun v : EisensteinSeries.gammaSet 1 1 0 => ‖liftSeed ψ v τ‖) :
    poincareSum ψ τ = ψ τ + ∑' c : ℕ+, ∑ d₀ : (ZMod c)ˣ, ∑' n : ℤ,
      liftSeed ψ (rowOfCD c (d₀.val.val + (c : ℤ) * n) ...) τ

/-- Explicit coset formula: for `γ` with bottom row `(c, d)`, `c ≥ 1`, `a' d ≡ 1 (mod c)`:
`(γ • τ : ℂ) = a'/c - 1/(c^2 * (τ + d/c))`. -/
lemma moebius_eq_sub_inv (γ : SL(2, ℤ)) (τ : ℍ) (hc : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ≠ 0) :
    ((γ • τ : ℍ) : ℂ) =
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) / ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) -
        1 / (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) ^ 2 *
          ((τ : ℂ) + ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) / ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ)))
```
